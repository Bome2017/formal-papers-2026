module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Haoran Zhu, "Quantum entropy
   and the Bannai--Ito multiplicity conjecture", arXiv:2609.12573,
   https://arxiv.org/abs/2609.12573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.QPolynomial
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Primitive Idempotents and Multi-Factor Hadamard Compression

This module formalizes Section 2 (`\label{sec:schemes}`) and the multi-factor diagonal Hadamard
compression lemma (`\label{lem:entrywise-product}`) from Section 3.1 of Gary Greaves and Haoran
Zhu, *"Quantum entropy and the Bannai--Ito multiplicity conjecture"*, `arXiv:2609.12573`.

Given a symmetric $d$-class association scheme $(A_i)_{i \in I}$ on a finite set $\mathfrak{X}$ and
a $Q$-polynomial primitive idempotent basis $(E_j)_{j = 0}^d$ (`E 0 = |X|⁻¹ • J_X`), we establish:
1. Real primitive idempotents `realIdempotent E j : Matrix X X ℝ` (`E_jᵀ = E_j^2 = E_j`), complex
   and real rank-multiplicity identities `(E j).rank = multiplicity (E j)` and
   `(realIdempotent E j).rank = multiplicity (E j)`, real Krein parameters
   `realKreinParam E i j k : ℝ`, Krein symmetry and reciprocity (`\label{prop:Krein}`), and
   Delsarte's triangle property (`\label{prop:triangle}`).
2. The diagonal embedding matrix `diagEmbed X t : Matrix (Fin t → X) X ℝ` (`D_t`), iterated
   entrywise product `hadamardFamily` / `hadamardPow` (`M_1 ∘ ⋯ ∘ M_t`, `E_1^{\circ t}`),
   and the compression identity `D_tᵀ (M_1 ⊗ ⋯ ⊗ M_t) D_t = M_1 ∘ ⋯ ∘ M_t`
   (`\label{lem:entrywise-product}`) on `Matrix.piKronecker` and `Matrix.kroneckerPower`.

## Main declarations

* `Papers.arxiv_2609_12573.realIdempotent`, `Papers.arxiv_2609_12573.realKreinParam`,
  `Papers.arxiv_2609_12573.rank_idempotent_eq_multiplicity`,
  `Papers.arxiv_2609_12573.rank_realIdempotent`:
  real primitive idempotents, rank-multiplicity identities, and real Krein parameters, with
  `krein_symm_and_reciprocity` (`\label{prop:Krein}`) and `qPolynomial_triangle`
  (`\label{prop:triangle}`).
* `Papers.arxiv_2609_12573.diagEmbed`, `Papers.arxiv_2609_12573.hadamardFamily`,
  `Papers.arxiv_2609_12573.hadamardPow`,
  `Papers.arxiv_2609_12573.transpose_diagEmbed_mul_kroneckerFamily_mul`,
  `Papers.arxiv_2609_12573.transpose_diagEmbed_mul_kroneckerPow_mul`:
  diagonal embedding $D_t$ and multi-factor Hadamard compression (`\label{lem:entrywise-product}`).

## Source correspondence

`arxiv.tex` (`arXiv:2609.12573`):
* `\label{eq:Krein-expansion}` (lines 255–257): `realIdempotent_hadamard_eq`.
* `\label{prop:Krein}` (Proposition 2.1, lines 264–273): `krein_symm_and_reciprocity`.
* `\label{prop:triangle}` (Proposition 2.2, lines 283–293): `qPolynomial_triangle`.
* `\label{lem:entrywise-product}` (Lemma 3.1, lines 312–322):
  `transpose_diagEmbed_mul_kroneckerFamily_mul`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_12573

open scoped Matrix BigOperators
open AssociationScheme

/-! ### Section 2: Real Primitive Idempotents and Krein Parameters -/

section RealScheme

/-- Real part matrix `(E j).map Complex.re` of the $j$-th primitive idempotent $E_j$. In a symmetric
association scheme, $E_j$ has real entries so `realIdempotent E j` embeds back to $E_j$ over `ℂ`. -/
def realIdempotent {X J : Type*} (E : J → Matrix X X ℂ) (j : J) : Matrix X X ℝ :=
  (E j).map Complex.re

/-- Definitional unfolding of `realIdempotent`. -/
lemma realIdempotent_def {X J : Type*} (E : J → Matrix X X ℂ) (j : J) :
    realIdempotent E j = (E j).map Complex.re := by rfl

@[simp, grind =] lemma realIdempotent_apply {X J : Type*} (E : J → Matrix X X ℂ) (j : J)
    (x y : X) : realIdempotent E j x y = (E j x y).re := by rfl

/-- Real Krein parameter $\mathrm{Re}(q_{ij}^k) \in \mathbb{R}$. -/
def realKreinParam {X J : Type*} [Fintype X] (E : J → Matrix X X ℂ) (i j k : J) : ℝ :=
  (kreinParam E i j k).re

/-- Definitional unfolding of `realKreinParam`. -/
lemma realKreinParam_def {X J : Type*} [Fintype X] (E : J → Matrix X X ℂ) (i j k : J) :
    realKreinParam E i j k = (kreinParam E i j k).re := by rfl

private lemma map_ofReal_injective {m n : Type*} :
    Function.Injective (fun M : Matrix m n ℝ ↦ M.map Complex.ofReal) := fun M N h ↦ by
  ext i j
  exact Complex.ofReal_injective (by simpa using congr_fun₂ h i j)

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- Rank of each complex primitive idempotent `E j` over `ℂ` equals
`AssociationScheme.multiplicity (E j)` ($m_j = \mathrm{rank}(E_j)$). -/
theorem rank_idempotent_eq_multiplicity {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A}
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (E j).rank = AssociationScheme.multiplicity (E j) := by
  have hrank := (hE.isHermitian j).rank_eq_re_trace_of_isIdempotentElem (hE.mul_self j)
  simp only [RCLike.re_to_complex, hE.trace_eq_multiplicity j, Complex.natCast_re] at hrank
  exact_mod_cast hrank

/-- Complexifying `realIdempotent E j` recovers `E j` in any symmetric association scheme. -/
theorem map_ofReal_realIdempotent {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (realIdempotent E j).map Complex.ofReal = E j := by
  ext x y
  simp only [Matrix.map_apply, realIdempotent_apply]
  have him := hsym.im_apply_eq_zero_of_isIdempotentElem (hE.mem_boseMesner j) (hE.mul_self j) x y
  exact Complex.ext rfl him.symm

/-- Each real primitive idempotent `realIdempotent E j` is symmetric: $E_j^{\mathsf{T}} = E_j$. -/
theorem isSymm_realIdempotent {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (realIdempotent E j).IsSymm := by
  have hS : (E j).IsSymm := hsym.isSymm_of_mem_boseMesnerSubmodule (hE.mem_boseMesner j)
  ext x y
  simpa [Matrix.transpose_apply] using congr_arg Complex.re (congr_fun₂ hS x y)

/-- Hermitian property of `realIdempotent E j` over `ℝ`. -/
theorem isHermitian_realIdempotent {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (realIdempotent E j).IsHermitian := by
  have hS := isSymm_realIdempotent hsym hE j
  ext x y
  simpa using congr_fun₂ hS x y

/-- Pairwise orthogonality and idempotence of real primitive idempotents:
$E_i E_j = \delta_{ij} E_i$. -/
theorem realIdempotent_mul_eq {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i j : J) :
    realIdempotent E i * realIdempotent E j = if i = j then realIdempotent E i else 0 := by
  apply map_ofReal_injective
  dsimp only
  have hmul : (realIdempotent E i * realIdempotent E j).map Complex.ofReal =
      (realIdempotent E i).map Complex.ofReal * (realIdempotent E j).map Complex.ofReal := by
    ext x y; simp [Matrix.mul_apply]
  rw [hmul, map_ofReal_realIdempotent hsym hE, map_ofReal_realIdempotent hsym hE, hE.mul_eq]
  split_ifs with hij
  · exact (map_ofReal_realIdempotent hsym hE i).symm
  · ext x y; simp

/-- Idempotence of each real primitive idempotent: $E_j E_j = E_j$. -/
theorem realIdempotent_mul_self {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    realIdempotent E j * realIdempotent E j = realIdempotent E j := by
  simpa using realIdempotent_mul_eq hsym hE j j

/-- Resolution of the identity $\sum_j E_j = I_{\mathfrak{X}}$ over `ℝ`. -/
theorem sum_realIdempotent {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A}
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    ∑ j : J, realIdempotent E j = 1 := by
  ext x y
  have h := congr_arg Complex.re (congr_fun₂ hE.sum_eq_one x y)
  by_cases hxy : x = y <;> simpa [Matrix.sum_apply, Matrix.one_apply, hxy] using h

/-- Trivial real primitive idempotent $E_{j_0} = |\mathfrak{X}|^{-1} J_{\mathfrak{X}}$. -/
theorem realIdempotent_j₀ {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A}
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    realIdempotent E j₀ = (Fintype.card X : ℝ)⁻¹ • allOnes X ℝ := by
  ext x y
  have h := congr_arg Complex.re (congr_fun₂ hE.apply_j₀ x y)
  simpa [allOnes] using h

/-- Every real primitive idempotent is nonzero. -/
theorem realIdempotent_ne_zero {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    realIdempotent E j ≠ 0 := fun h0 ↦ by
  apply hE.ne_zero j
  rw [← map_ofReal_realIdempotent hsym hE j, h0]
  ext x y; simp

/-- Linear independence of the real primitive idempotents over `ℝ`. -/
theorem linearIndependent_realIdempotent {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) :
    LinearIndependent ℝ (realIdempotent E) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcℂ : ∑ l : J, (c l : ℂ) • E l = 0 := by
    ext x y
    have hxy := congr_arg Complex.ofReal (congr_fun₂ hc x y)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] at hxy ⊢
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hxy
    congr 1
    exact (congr_fun₂ (map_ofReal_realIdempotent hsym hE l) x y).symm
  exact Complex.ofReal_eq_zero.mp (Fintype.linearIndependent_iff.mp hE.linearIndependent _ hcℂ j)

/-- Every diagonal entry of `realIdempotent E j` equals $m_j / |\mathfrak{X}|$. -/
theorem realIdempotent_diag_apply {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A}
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (j : J) (x : X) :
    realIdempotent E j x x =
      (AssociationScheme.multiplicity (E j) : ℝ) / (Fintype.card X : ℝ) := by
  classical
  have hE_eq := congr_fun₂ (hE.idempotent_eq_sum_secondEigenmatrix j) x x
  have hA0 : A i₀ x x = 1 := by simpa using congr_fun₂ hA.apply_i₀ x x
  have hsum : ∑ i : I, secondEigenmatrix A E i j * A i x x = secondEigenmatrix A E i₀ j := by
    rw [Finset.sum_eq_single i₀]
    · rw [hA0, mul_one]
    · intro i _ hi
      have hz := apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix
        hA.sum_eq_allOnes hA0 hi
      rw [hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hE_eq
  rw [hsum, hE.secondEigenmatrix_i₀ j] at hE_eq
  have hcast : (Fintype.card X : ℂ)⁻¹ * (AssociationScheme.multiplicity (E j) : ℂ) =
      (((AssociationScheme.multiplicity (E j) : ℝ) / (Fintype.card X : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast] at hE_eq
  simpa using congr_arg Complex.re hE_eq

/-- Trace of `realIdempotent E j` equals the multiplicity $m_j$. -/
theorem trace_realIdempotent {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A}
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (realIdempotent E j).trace = (AssociationScheme.multiplicity (E j) : ℝ) := by
  have h := congr_arg Complex.re (hE.trace_eq_multiplicity j)
  simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using h

/-- Rank of `realIdempotent E j` over `ℝ` equals `AssociationScheme.multiplicity (E j)`
($m_j = \mathrm{rank}(E_j)$). -/
theorem rank_realIdempotent {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (realIdempotent E j).rank = AssociationScheme.multiplicity (E j) := by
  have hrank := (isHermitian_realIdempotent hsym hE j).rank_eq_re_trace_of_isIdempotentElem
    (realIdempotent_mul_self hsym hE j)
  simp only [RCLike.re_to_real, trace_realIdempotent hE j] at hrank
  exact_mod_cast hrank

/-- Real Krein expansion (`\label{eq:Krein-expansion}`):
$E_i \circ E_j = |\mathfrak{X}|^{-1} \sum_{k} q_{ij}^k E_k$. -/
theorem realIdempotent_hadamard_eq {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i j : J) :
    realIdempotent E i ⊙ realIdempotent E j =
      (Fintype.card X : ℝ)⁻¹ • ∑ k : J, realKreinParam E i j k • realIdempotent E k := by
  ext x y
  have h := congr_arg Complex.re (congr_fun₂ (hE.hadamard_eq_smul_sum_kreinParam i j) x y)
  have him_x : (E i x y).im = 0 :=
    hsym.im_apply_eq_zero_of_isIdempotentElem (hE.mem_boseMesner i) (hE.mul_self i) x y
  have him_y : (E j x y).im = 0 :=
    hsym.im_apply_eq_zero_of_isIdempotentElem (hE.mem_boseMesner j) (hE.mul_self j) x y
  have him_q : ∀ k : J, (kreinParam E i j k).im = 0 := hE.im_kreinParam_eq_zero i j
  simpa [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum,
    Complex.mul_re, him_x, him_y, him_q, realKreinParam] using h

/-- Nonnegativity of real Krein parameters: $q_{ij}^k \ge 0$. -/
theorem realKreinParam_nonneg {J : Type*} [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A}
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j k : J) :
    0 ≤ realKreinParam E i j k :=
  hE.re_kreinParam_nonneg i j k

/-- **Proposition 2.1 (`\label{prop:Krein}`)**: Krein parameter symmetry $q_{ij}^k = q_{ji}^k$ and
multiplicity reciprocity $q_{ij}^k m_k = q_{ik}^j m_j$ in a symmetric $d$-class association
scheme. -/
theorem krein_symm_and_reciprocity {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) (i j k : Fin (d + 1)) :
    realKreinParam E i j k = realKreinParam E j i k ∧
      realKreinParam E i j k * (AssociationScheme.multiplicity (E k) : ℝ) =
        realKreinParam E i k j * (AssociationScheme.multiplicity (E j) : ℝ) := by
  refine ⟨congr_arg Complex.re (kreinParam_comm E i j k), ?_⟩
  have h := congr_arg Complex.re (hE.multiplicity_mul_kreinParam_of_isSymm hsym i j k)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  rw [realKreinParam_def, realKreinParam_def]
  linarith

/-- **Proposition 2.2 (`\label{prop:triangle}`, Delsarte's Theorem 5.16)**: for a $Q$-polynomial
ordering $E_0, \dots, E_d$ of a symmetric association scheme, $q_{ij}^k = 0$ unless
$|i - j| \le k \le i + j$, and $q_{ij}^{i + j} > 0$ whenever $i + j \le d$. -/
theorem qPolynomial_triangle {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial) :
    (∀ i j k : Fin (d + 1), ¬ (Nat.dist i.val j.val ≤ k.val ∧ k.val ≤ i.val + j.val) →
      realKreinParam E i j k = 0) ∧
    (∀ (i j : Fin (d + 1)) (h : i.val + j.val ≤ d),
      0 < realKreinParam E i j ⟨i.val + j.val, Nat.lt_succ_of_le h⟩) := by
  refine ⟨fun i j k hnot ↦ ?_, fun i j h ↦ hQ.re_kreinParam_add_pos h⟩
  rw [realKreinParam_def, hQ.kreinParam_eq_zero_of_not_triangle hsym hnot, Complex.zero_re]

end RealScheme

/-! ### Section 3.1: Multi-Factor Kronecker/Hadamard Products and Diagonal Compression -/

section EntrywiseCompression

/-- Diagonal embedding matrix $D_t \in \mathrm{Mat}_{\mathfrak{X}^t, \mathfrak{X}}(\mathbb{R})$ with
$[D_t]_{x, y} = 1$ if $x_s = y$ for all $s \in \mathrm{Fin}\,t$ and $0$ otherwise. -/
def diagEmbed (X : Type*) [DecidableEq X] (t : ℕ) : Matrix (Fin t → X) X ℝ :=
  Matrix.of fun x y ↦ if ∀ s : Fin t, x s = y then 1 else 0

/-- Definitional unfolding of `diagEmbed`. -/
lemma diagEmbed_def (X : Type*) [DecidableEq X] (t : ℕ) :
    diagEmbed X t = Matrix.of fun x y ↦ if ∀ s : Fin t, x s = y then 1 else 0 := by rfl

@[simp, grind =] lemma diagEmbed_apply {X : Type*} [DecidableEq X] {t : ℕ}
    (x : Fin t → X) (y : X) :
    diagEmbed X t x y = if ∀ s : Fin t, x s = y then 1 else 0 := by rfl

/-- At $t = 1$, $D_1 = I_{\mathfrak{X}}$ under `Equiv.funUnique (Fin 1) X`. -/
theorem diagEmbed_one (X : Type*) [DecidableEq X] :
    (diagEmbed X 1).submatrix (Equiv.funUnique (Fin 1) X).symm id = (1 : Matrix X X ℝ) := by
  ext x y
  simp [Matrix.one_apply]

/-- Multi-factor entrywise (Hadamard) product $M_0 \circ \cdots \circ M_{t-1} \in
\mathrm{Mat}_{\mathfrak{X}}(\mathbb{R})$ with entry $\prod_{s < t} (M_s)_{x, y}$. -/
def hadamardFamily {X : Type*} {t : ℕ} (M : Fin t → Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ ∏ s : Fin t, M s x y

/-- Definitional unfolding of `hadamardFamily`. -/
lemma hadamardFamily_def {X : Type*} {t : ℕ} (M : Fin t → Matrix X X ℝ) :
    hadamardFamily M = Matrix.of fun x y ↦ ∏ s : Fin t, M s x y := by rfl

@[simp, grind =] lemma hadamardFamily_apply {X : Type*} {t : ℕ} (M : Fin t → Matrix X X ℝ)
    (x y : X) :
    hadamardFamily M x y = ∏ s : Fin t, M s x y := by rfl

/-- $t$-fold entrywise (Hadamard) power $M^{\circ t} \in \mathrm{Mat}_{\mathfrak{X}}(\mathbb{R})$.
-/
def hadamardPow {X : Type*} (M : Matrix X X ℝ) (t : ℕ) : Matrix X X ℝ :=
  hadamardFamily fun _ : Fin t ↦ M

/-- Definitional unfolding of `hadamardPow`. -/
lemma hadamardPow_def {X : Type*} (M : Matrix X X ℝ) (t : ℕ) :
    hadamardPow M t = hadamardFamily fun _ : Fin t ↦ M := by rfl

@[simp, grind =] lemma hadamardPow_apply {X : Type*} (M : Matrix X X ℝ) (t : ℕ) (x y : X) :
    hadamardPow M t x y = M x y ^ t := by
  simp [hadamardPow]

/-- One-fold Hadamard power is the matrix itself: $M^{\circ 1} = M$. -/
@[simp] lemma hadamardPow_one {X : Type*} (M : Matrix X X ℝ) : hadamardPow M 1 = M := by
  ext x y; simp

/-- Step identity $M^{\circ (t + 1)} = M \odot M^{\circ t}$. -/
lemma hadamardPow_succ {X : Type*} (M : Matrix X X ℝ) (t : ℕ) :
    hadamardPow M (t + 1) = M ⊙ hadamardPow M t := by
  ext x y; simp [pow_succ']

/-- **Lemma 3.1 (`\label{lem:entrywise-product}`)**: for any $t$ (in particular any positive integer
$t$) and $M_1, \dots, M_t \in \mathrm{Mat}_{\mathfrak{X}}(\mathbb{R})$,
$D_t^{\mathsf{T}} (M_1 \otimes \cdots \otimes M_t) D_t = M_1 \circ \cdots \circ M_t$. -/
theorem transpose_diagEmbed_mul_kroneckerFamily_mul {X : Type*} [Fintype X] [DecidableEq X]
    {t : ℕ} (M : Fin t → Matrix X X ℝ) :
    (diagEmbed X t)ᵀ * Matrix.piKronecker M * diagEmbed X t = hadamardFamily M := by
  ext x y
  have hconst_iff (z : Fin t → X) (u : X) : (∀ s : Fin t, z s = u) ↔ z = fun _ ↦ u :=
    ⟨fun h ↦ funext h, fun h s ↦ congr_fun h s⟩
  have hL : ((diagEmbed X t)ᵀ * Matrix.piKronecker M) x =
      fun w ↦ ∏ s : Fin t, M s x (w s) := by
    ext w
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ : Fin t ↦ x)]
    · simp
    · intro z _ hz
      have hnot : ¬ (∀ s : Fin t, z s = x) := mt (hconst_iff z x).mp hz
      simp [Matrix.transpose_apply, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ : Fin t ↦ y)]
  · have hx := congr_fun hL (fun _ : Fin t ↦ y)
    simp [hx]
  · intro z _ hz
    have hnot : ¬ (∀ s : Fin t, z s = y) := mt (hconst_iff z y).mp hz
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Power specialization of Lemma 3.1: $D_t^{\mathsf{T}} M^{\otimes t} D_t = M^{\circ t}$. -/
theorem transpose_diagEmbed_mul_kroneckerPow_mul {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) (t : ℕ) :
    (diagEmbed X t)ᵀ * M.kroneckerPower (Fin t) * diagEmbed X t = hadamardPow M t := by
  have h : M.kroneckerPower (Fin t) = Matrix.piKronecker fun _ : Fin t ↦ M := by
    ext x y
    simp [Matrix.kroneckerPower_apply]
  rw [h]
  exact transpose_diagEmbed_mul_kroneckerFamily_mul fun _ ↦ M

end EntrywiseCompression

end Papers.arxiv_2609_12573
