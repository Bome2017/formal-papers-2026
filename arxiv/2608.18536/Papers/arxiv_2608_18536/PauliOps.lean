module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.Defs

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Tactic.Positivity

/-!
# Multi-Qubit Pauli Basis, Elementary Clifford Gates, and the Cyclic Twirl

This module develops the algebraic calculus of single-qubit and multi-qubit Pauli matrices,
Hilbert–Schmidt orthogonality and operator expansion in the Pauli basis, the elementary gates
$H, S, R = HS, \mathrm{CNOT}_{1\to 2}, \mathrm{SWAP}$, and Remark 2.1 of Emile Anand, Elia
Gorokhovsky, Jennifer Hritz, and Jingtong
Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*
(`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.trace_pauliString_mul_pauliString`,
  `Papers.arxiv_2608_18536.eq_sum_trace_pauliString_smul`: Hilbert–Schmidt orthogonality and
  Pauli operator basis expansion.
* `Papers.arxiv_2608_18536.pauliSupport`, `Papers.arxiv_2608_18536.pauliWeight`,
  `Papers.arxiv_2608_18536.pauliBinarySupport`: support, Hamming weight, and binary support
  string of a Pauli index string.
* `Papers.arxiv_2608_18536.hadamardMat`, `Papers.arxiv_2608_18536.phaseMat`,
  `Papers.arxiv_2608_18536.cyclicTwirlMat`, `Papers.arxiv_2608_18536.cnotMat`: elementary
  single-qubit and two-qubit Clifford gates and the cyclic twirl identities $RXR^\dagger = -Y$,
  $RYR^\dagger = -Z$, $RZR^\dagger = X$, $R^3 = e^{i\pi/4}I$.
* `Papers.arxiv_2608_18536.eq_smul_one_of_commute_singlePauli`: centralizer characterization
  for $2 \times 2$ complex matrices commuting with all Pauli operators.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.1 (lines 105–128): `singlePauli_*`, `pauliSupport`, `pauliWeight`,
    `pauliBinarySupport`, `trace_pauliString_mul_pauliString`, `eq_sum_trace_pauliString_smul`,
    `hadamardMat`, `phaseMat`, `cnotMat`, `swapMat_*`.
  - Remark 2.1 (`\label{rmk:cyclic-local-twirl}`, lines 278–283): `cyclicTwirlMat`,
    `cyclicTwirlMat_conj_pauliX`, `cyclicTwirlMat_conj_pauliY`, `cyclicTwirlMat_conj_pauliZ`,
    `cyclicTwirlMat_pow_three`, `cyclicTwirlMat_pow_three_conj`,
    `exists_cyclicTwirlMat_pow_conj_singlePauli`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix

namespace Papers.arxiv_2608_18536

variable {n : ℕ}

/-! ### 1. Single-Qubit Pauli Calculus -/

/-- Index $0$ of `singlePauli` is the $2 \times 2$ identity matrix $\sigma_0 = I$. -/
@[simp, grind =] lemma singlePauli_zero : singlePauli 0 = 1 := rfl
/-- Index $1$ of `singlePauli` is the complexified Pauli-$X$ matrix $\sigma_1 = X$. -/
@[grind =]
lemma singlePauli_one : singlePauli 1 = QuantumInformation.pauliXMat.map Complex.ofReal := rfl
/-- Index $2$ of `singlePauli` is the Pauli-$Y$ matrix $\sigma_2 = Y$. -/
@[grind =] lemma singlePauli_two : singlePauli 2 = QuantumInformation.pauliYMat := rfl
/-- Index $3$ of `singlePauli` is the complexified Pauli-$Z$ matrix $\sigma_3 = Z$. -/
@[grind =]
lemma singlePauli_three : singlePauli 3 = QuantumInformation.pauliZMat.map Complex.ofReal := rfl

/-- Every single-qubit Pauli matrix is Hermitian ($\sigma_a^\dagger = \sigma_a$). -/
@[simp] lemma singlePauli_conjTranspose (a : Fin 4) : (singlePauli a)ᴴ = singlePauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [singlePauli_def]

/-- Every single-qubit Pauli matrix satisfies `Matrix.IsHermitian`. -/
lemma singlePauli_isHermitian (a : Fin 4) : (singlePauli a).IsHermitian :=
  singlePauli_conjTranspose a

/-- Every single-qubit Pauli matrix is an involution ($\sigma_a^2 = I_2$). -/
@[simp] lemma singlePauli_mul_self (a : Fin 4) : singlePauli a * singlePauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every single-qubit Pauli matrix is unitary. -/
lemma singlePauli_mem_unitaryGroup (a : Fin 4) :
    singlePauli a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    singlePauli_conjTranspose, singlePauli_mul_self]

/-- The trace of $\sigma_a$ is $2$ if $a = 0$ and $0$ otherwise. -/
@[simp] lemma trace_singlePauli (a : Fin 4) :
    (singlePauli a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [singlePauli_def, Matrix.trace, Fin.sum_univ_two]

/-- Hilbert–Schmidt orthogonality of single-qubit Pauli matrices:
$\mathrm{tr}(\sigma_a \sigma_b) = 2\,\mathbf{1}\{a = b\}$. -/
@[simp] lemma trace_singlePauli_mul_singlePauli (a b : Fin 4) :
    (singlePauli a * singlePauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [singlePauli_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise completeness relation for the single-qubit Pauli matrices:
$\sum_{a \in \mathrm{Fin}\,4} (\sigma_a)_{x,y} (\sigma_a)_{z,w} = 2\,\delta_{x,w}\delta_{y,z}$. -/
lemma sum_singlePauli_mul_singlePauli_apply (x y z w : Fin 2) :
    (∑ a : Fin 4, singlePauli a x y * singlePauli a z w) =
      if x = w ∧ y = z then 2 else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
    simp [singlePauli_def, Fin.sum_univ_four] <;> ring

/-- At state $|0\rangle$, the $(0, 0)$ entry of $\sigma_a$ equals $1$ when $a \in \{0, 3\}$ and
$0$ when $a \in \{1, 2\}$. -/
lemma singlePauli_apply_zero_zero (a : Fin 4) :
    singlePauli a 0 0 = if a = 0 ∨ a = 3 then 1 else 0 := by
  fin_cases a <;> simp [singlePauli_def]

/-- Distinct non-identity single-qubit Pauli matrices anticommute:
for $a, b \in \{1, 2, 3\}$ with $a \ne b$, $\sigma_a \sigma_b = -\sigma_b \sigma_a$. -/
lemma singlePauli_mul_eq_neg_mul_of_ne {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    singlePauli a * singlePauli b = -(singlePauli b * singlePauli a) := by
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating $\sigma_b$ by $\sigma_a$ multiplies $\sigma_b$ by $-1$ if $a, b \in \{1, 2, 3\}$
are distinct, and leaves $\sigma_b$ unchanged otherwise. -/
lemma singlePauli_conj_singlePauli (a b : Fin 4) :
    singlePauli a * singlePauli b * (singlePauli a)ᴴ =
      (if decide (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) then (-1 : ℂ) else 1) • singlePauli b := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Centralizer characterization on $M_2(\mathbb{C})$: any matrix commuting with $\sigma_1 = X$
and $\sigma_3 = Z$ is a scalar multiple of the identity $I_2$. -/
lemma eq_smul_one_of_commute_singlePauli {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : M * singlePauli 1 = singlePauli 1 * M)
    (hZ : M * singlePauli 3 = singlePauli 3 * M) :
    ∃ z : ℂ, M = z • 1 := by
  have h01 : M 0 1 = 0 := by
    have he : -(M 0 1) = M 0 1 := by
      simpa [singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hZ 0 1
    have h2 : (2 : ℂ) * M 0 1 = 0 := by linear_combination -he
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h10 : M 1 0 = 0 := by
    have he : M 1 0 = -(M 1 0) := by
      simpa [singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hZ 1 0
    have h2 : (2 : ℂ) * M 1 0 = 0 := by linear_combination he
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hdiag : M 0 0 = M 1 1 := by
    simpa [singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hX 0 1
  refine ⟨M 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag]

/-! ### 2. Multi-Qubit Pauli Strings, Support, Weight, and Completeness -/

/-- Entrywise evaluation of `pauliString`:
$(\sigma_\nu)_{x, y} = \prod_{i=1}^n (\sigma_{\nu_i})_{x_i, y_i}$. -/
@[simp, grind =] lemma pauliString_apply (ν : Fin n → Fin 4) (x y : Fin n → Fin 2) :
    pauliString ν x y = ∏ i : Fin n, singlePauli (ν i) (x i) (y i) := by simp [pauliString_def]

/-- The support $\mathrm{supp}(\nu) = \{i \in [n] \mid \nu_i \ne 0\}$ of a Pauli index string
$\nu : \mathrm{Fin}\,n \to \mathrm{Fin}\,4$. -/
def pauliSupport (ν : Fin n → Fin 4) : Finset (Fin n) := Finset.univ.filter (fun i ↦ ν i ≠ 0)
/-- Definitional expansion of `pauliSupport`. -/
lemma pauliSupport_def (ν : Fin n → Fin 4) :
    pauliSupport ν = Finset.univ.filter (fun i ↦ ν i ≠ 0) := rfl
/-- A site $i$ belongs to `pauliSupport ν` if and only if $\nu_i \ne 0$. -/
@[simp, grind =] lemma mem_pauliSupport_iff {ν : Fin n → Fin 4} {i : Fin n} :
    i ∈ pauliSupport ν ↔ ν i ≠ 0 := by simp [pauliSupport_def]
/-- The support of the all-zero Pauli index string $0^n$ is empty. -/
@[simp] lemma pauliSupport_zero : pauliSupport (0 : Fin n → Fin 4) = ∅ := by ext i; simp

/-- The Pauli weight $w(\nu) = |\mathrm{supp}(\nu)|$ of a Pauli index string
$\nu : \mathrm{Fin}\,n \to \mathrm{Fin}\,4$. -/
def pauliWeight (ν : Fin n → Fin 4) : ℕ := (pauliSupport ν).card
/-- Definitional expansion of `pauliWeight`. -/
lemma pauliWeight_def (ν : Fin n → Fin 4) : pauliWeight ν = (pauliSupport ν).card := rfl
/-- The Pauli weight of the all-zero string $0^n$ is $0$. -/
@[simp] lemma pauliWeight_zero : pauliWeight (0 : Fin n → Fin 4) = 0 := by simp [pauliWeight_def]
/-- The Pauli weight of $\nu$ vanishes if and only if $\nu = 0$. -/
@[simp] lemma pauliWeight_eq_zero_iff {ν : Fin n → Fin 4} : pauliWeight ν = 0 ↔ ν = 0 := by
  simp [pauliWeight_def, Finset.card_eq_zero, Finset.ext_iff, funext_iff]
/-- The Pauli weight of $\nu$ is at least $1$ if and only if $\nu \ne 0$. -/
lemma one_le_pauliWeight_iff {ν : Fin n → Fin 4} : 1 ≤ pauliWeight ν ↔ ν ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, pauliWeight_eq_zero_iff]
/-- The Pauli weight of any $n$-qubit Pauli index string is at most $n$. -/
lemma pauliWeight_le (ν : Fin n → Fin 4) : pauliWeight ν ≤ n := by
  simpa [pauliWeight_def] using Finset.card_le_univ (pauliSupport ν)
/-- Explicit formula for the Pauli weight of a two-qubit string `![a, b]`. -/
lemma pauliWeight_pair (a b : Fin 4) :
    pauliWeight ![a, b] = (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> decide
/-- Any non-identity two-qubit Pauli string has weight $1$ or $2$. -/
lemma pauliWeight_eq_one_or_two_of_ne_zero {ν : Fin 2 → Fin 4} (hν : ν ≠ 0) :
    pauliWeight ν = 1 ∨ pauliWeight ν = 2 := by
  have h1 : 1 ≤ pauliWeight ν := one_le_pauliWeight_iff.mpr hν
  have h2 : pauliWeight ν ≤ 2 := pauliWeight_le ν
  omega

/-- The binary support string $b(\nu) \in \{0, 1\}^n$ recording the non-identity positions of
$\nu : \mathrm{Fin}\,n \to \mathrm{Fin}\,4$. -/
def pauliBinarySupport (ν : Fin n → Fin 4) : Fin n → Bool := fun i ↦ decide (ν i ≠ 0)
/-- Definitional expansion of `pauliBinarySupport`. -/
lemma pauliBinarySupport_def (ν : Fin n → Fin 4) :
    pauliBinarySupport ν = fun i ↦ decide (ν i ≠ 0) := rfl
/-- Coordinate evaluation of `pauliBinarySupport`. -/
@[simp, grind =] lemma pauliBinarySupport_apply (ν : Fin n → Fin 4) (i : Fin n) :
    pauliBinarySupport ν i = decide (ν i ≠ 0) := rfl
/-- The binary support of the all-zero Pauli string is the constant `false` string. -/
@[simp] lemma pauliBinarySupport_zero :
    pauliBinarySupport (0 : Fin n → Fin 4) = fun _ ↦ false := by ext i; simp
/-- The support of `pauliBinarySupport ν` coincides with `pauliSupport ν`. -/
lemma filter_pauliBinarySupport_eq_pauliSupport (ν : Fin n → Fin 4) :
    Finset.univ.filter (fun i ↦ pauliBinarySupport ν i = true) = pauliSupport ν := by ext i; simp

/-- The all-zero Pauli string $\sigma_{0^n}$ is the identity matrix on
$(\mathbb{C}^2)^{\otimes n}$. -/
@[simp] lemma pauliString_zero : pauliString (0 : Fin n → Fin 4) = 1 := by simp [pauliString_def]
/-- Every $n$-qubit Pauli string is Hermitian ($\sigma_\nu^\dagger = \sigma_\nu$). -/
@[simp] lemma pauliString_conjTranspose (ν : Fin n → Fin 4) :
    (pauliString ν)ᴴ = pauliString ν := by simp [pauliString_def]
/-- Every $n$-qubit Pauli string satisfies `Matrix.IsHermitian`. -/
lemma pauliString_isHermitian (ν : Fin n → Fin 4) : (pauliString ν).IsHermitian :=
  pauliString_conjTranspose ν
/-- Product factorization of two $n$-qubit Pauli strings as a multi-factor Kronecker product. -/
lemma pauliString_mul_pauliString (μ ν : Fin n → Fin 4) :
    pauliString μ * pauliString ν =
      Matrix.piKronecker (fun i ↦ singlePauli (μ i) * singlePauli (ν i)) := by
  rw [pauliString_def, pauliString_def, Matrix.piKronecker_mul]
/-- Every $n$-qubit Pauli string is an involution ($\sigma_\nu^2 = I_{2^n}$). -/
@[simp] lemma pauliString_mul_self (ν : Fin n → Fin 4) :
    pauliString ν * pauliString ν = 1 := by rw [pauliString_mul_pauliString]; simp
/-- Every $n$-qubit Pauli string is unitary. -/
lemma pauliString_mem_unitaryGroup (ν : Fin n → Fin 4) :
    pauliString ν ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    pauliString_conjTranspose, pauliString_mul_self]

/-- The trace of an $n$-qubit Pauli string $\sigma_\nu$ equals $2^n$ if $\nu = 0$ and $0$
otherwise. -/
@[simp] lemma trace_pauliString (ν : Fin n → Fin 4) :
    (pauliString ν).trace = if ν = 0 then (2 : ℂ) ^ n else 0 := by
  rw [pauliString_def, Matrix.trace_piKronecker]
  by_cases h : ν = 0
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hi0 : ν i ≠ 0 := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0])

/-- Hilbert–Schmidt orthogonality of $n$-qubit Pauli strings:
$\mathrm{tr}(\sigma_\mu \sigma_\nu) = 2^n \mathbf{1}\{\mu = \nu\}$. -/
@[simp] lemma trace_pauliString_mul_pauliString (μ ν : Fin n → Fin 4) :
    (pauliString μ * pauliString ν).trace = if μ = ν then (2 : ℂ) ^ n else 0 := by
  rw [pauliString_mul_pauliString, Matrix.trace_piKronecker]
  by_cases h : μ = ν
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The map $\nu \mapsto \sigma_\nu$ from Pauli index strings to matrices is injective. -/
lemma pauliString_injective : Function.Injective (pauliString (n := n)) := by
  intro μ ν h; by_contra hne
  have htr := congrArg (fun M ↦ (pauliString μ * M).trace) h
  simp [hne] at htr

/-- Uniqueness of the sign $s \in \mathrm{Bool}$ and index string
$\mu : \mathrm{Fin}\,n \to \mathrm{Fin}\,4$ in a signed Pauli string $(-1)^s \sigma_\mu$. -/
lemma signed_pauliString_inj {s₁ s₂ : Bool} {μ₁ μ₂ : Fin n → Fin 4}
    (h : (if s₁ then (-1 : ℂ) else 1) • pauliString μ₁ =
      (if s₂ then (-1 : ℂ) else 1) • pauliString μ₂) :
    s₁ = s₂ ∧ μ₁ = μ₂ := by
  have htr := congrArg (fun M ↦ (M * pauliString μ₂).trace) h
  simp only [smul_mul_assoc, trace_smul, trace_pauliString_mul_pauliString,
    ↓reduceIte, smul_eq_mul] at htr
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hμ : μ₁ = μ₂ := by
    by_contra hne
    simp only [hne, ↓reduceIte, mul_zero] at htr
    rcases mul_eq_zero.mp htr.symm with hs | h2
    · cases s₂ <;> norm_num at hs
    · exact h2n h2
  subst hμ; simp only [↓reduceIte] at htr
  have hs := mul_right_cancel₀ h2n htr
  refine ⟨?_, rfl⟩
  cases s₁ <;> cases s₂ <;> norm_num at hs <;> rfl

/-- Multi-qubit Pauli completeness relation:
$\sum_{\nu \in \{0,1,2,3\}^n} (\sigma_\nu)_{x,y} (\sigma_\nu)_{z,w} =
2^n \delta_{x,w} \delta_{y,z}$. -/
lemma sum_pauliString_mul_pauliString_apply (x y z w : Fin n → Fin 2) :
    (∑ ν : Fin n → Fin 4, pauliString ν x y * pauliString ν z w) =
      if x = w ∧ y = z then (2 : ℂ) ^ n else 0 := by
  calc
    (∑ ν : Fin n → Fin 4, pauliString ν x y * pauliString ν z w)
      = ∑ ν : Fin n → Fin 4, ∏ i : Fin n,
          (singlePauli (ν i) (x i) (y i) * singlePauli (ν i) (z i) (w i)) := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [pauliString_apply, pauliString_apply, ← Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ a : Fin 4,
          (singlePauli a (x i) (y i) * singlePauli a (z i) (w i)) :=
        (Fintype.prod_sum fun i a ↦
          singlePauli a (x i) (y i) * singlePauli a (z i) (w i)).symm
    _ = ∏ i : Fin n, (if x i = w i ∧ y i = z i then (2 : ℂ) else 0) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [sum_singlePauli_mul_singlePauli_apply]
    _ = if x = w ∧ y = z then (2 : ℂ) ^ n else 0 := by
        by_cases h : x = w ∧ y = z
        · rcases h with ⟨hxw, hyz⟩; subst hxw; subst hyz; simp
        · simp only [h, ↓reduceIte]
          have hnot : ¬ ∀ i : Fin n, x i = w i ∧ y i = z i := fun hall ↦
            h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
          obtain ⟨i, hi⟩ := not_forall.mp hnot
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Operator basis decomposition in the $n$-qubit Pauli basis:
$A = 2^{-n} \sum_{\nu \in \{0,1,2,3\}^n} \mathrm{tr}(\sigma_\nu A)\,\sigma_\nu$. -/
theorem eq_sum_trace_pauliString_smul (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    A = ((2 : ℂ) ^ n)⁻¹ • ∑ ν : Fin n → Fin 4, (pauliString ν * A).trace • pauliString ν := by
  ext x y
  have hsum :
      (∑ ν : Fin n → Fin 4, (pauliString ν * A).trace * pauliString ν x y) =
        (2 : ℂ) ^ n * A x y := by
    calc
      (∑ ν : Fin n → Fin 4, (pauliString ν * A).trace * pauliString ν x y)
        = ∑ ν : Fin n → Fin 4,
            (∑ z : Fin n → Fin 2, ∑ w : Fin n → Fin 2, pauliString ν z w * A w z) *
              pauliString ν x y := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_; simp [Matrix.trace, Matrix.mul_apply]
      _ = ∑ z : Fin n → Fin 2, ∑ w : Fin n → Fin 2,
            A w z * (∑ ν : Fin n → Fin 4, pauliString ν x y * pauliString ν z w) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
      _ = ∑ z : Fin n → Fin 2, ∑ w : Fin n → Fin 2,
            A w z * (if x = w ∧ y = z then (2 : ℂ) ^ n else 0) := by
          simp_rw [sum_pauliString_mul_pauliString_apply]
      _ = (2 : ℂ) ^ n * A x y := by
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single x]
            · simp [mul_comm]
            · intro w _ hwx; simp [hwx.symm]
            · simp
          · intro z _ hzy; exact Finset.sum_eq_zero fun w _ ↦ by simp [hzy.symm]
          · simp
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hsum]
  rw [inv_mul_cancel_left₀ (pow_ne_zero n two_ne_zero)]

/-! ### 3. Elementary Clifford Gates and the Cyclic Local Twirl (Remark 2.1) -/

private lemma cpx_sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by positivity)

/-- The single-qubit Hadamard gate
$H = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1 : Matrix (Fin 2) (Fin 2) ℂ)
/-- Definitional expansion of `hadamardMat`. -/
lemma hadamardMat_def :
    hadamardMat = ((Real.sqrt 2 : ℂ)⁻¹) • (Matrix.of fun
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
/-- The Hadamard gate is Hermitian ($H^\dagger = H$). -/
@[simp] lemma hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamardMat_def]
/-- The Hadamard gate is an involution ($H^2 = I_2$). -/
@[simp] lemma hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardMat_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [cpx_sqrt_two_sq]
/-- The Hadamard gate is unitary. -/
lemma hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    hadamardMat_conjTranspose, hadamardMat_mul_self]
/-- Conjugating $X$ by $H$ yields $Z$ ($HXH^\dagger = Z$). -/
lemma hadamardMat_conj_pauliX :
    hadamardMat * singlePauli 1 * hadamardMatᴴ = singlePauli 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardMat_def, singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [cpx_sqrt_two_sq]
/-- Conjugating $Y$ by $H$ yields $-Y$ ($HYH^\dagger = -Y$). -/
lemma hadamardMat_conj_pauliY :
    hadamardMat * singlePauli 2 * hadamardMatᴴ = -singlePauli 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardMat_def, singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [cpx_sqrt_two_sq] <;> ring
/-- Conjugating $Z$ by $H$ yields $X$ ($HZH^\dagger = X$). -/
lemma hadamardMat_conj_pauliZ :
    hadamardMat * singlePauli 3 * hadamardMatᴴ = singlePauli 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardMat_def, singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [cpx_sqrt_two_sq]

/-- The single-qubit phase gate $S = \begin{pmatrix} 1 & 0 \\ 0 & i \end{pmatrix}$. -/
def phaseMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => Complex.I
/-- Definitional expansion of `phaseMat`. -/
lemma phaseMat_def :
    phaseMat = Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => Complex.I := rfl
/-- Right unitary identity for the phase gate ($SS^\dagger = I_2$). -/
@[simp] lemma phaseMat_mul_conjTranspose : phaseMat * phaseMatᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phaseMat_def, Matrix.mul_apply, Fin.sum_univ_two]
/-- Left unitary identity for the phase gate ($S^\dagger S = I_2$). -/
@[simp] lemma phaseMat_conjTranspose_mul : phaseMatᴴ * phaseMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phaseMat_def, Matrix.mul_apply, Fin.sum_univ_two]
/-- The phase gate is unitary. -/
lemma phaseMat_mem_unitaryGroup : phaseMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseMat_mul_conjTranspose]
/-- Conjugating $X$ by $S$ yields $Y$ ($SXS^\dagger = Y$). -/
@[simp] lemma phaseMat_conj_pauliX : phaseMat * singlePauli 1 * phaseMatᴴ = singlePauli 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phaseMat_def, singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two]
/-- Conjugating $Y$ by $S$ yields $-X$ ($SYS^\dagger = -X$). -/
@[simp] lemma phaseMat_conj_pauliY : phaseMat * singlePauli 2 * phaseMatᴴ = -singlePauli 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phaseMat_def, singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two]
/-- Conjugating $Z$ by $S$ leaves $Z$ fixed ($SZS^\dagger = Z$). -/
@[simp] lemma phaseMat_conj_pauliZ : phaseMat * singlePauli 3 * phaseMatᴴ = singlePauli 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phaseMat_def, singlePauli_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The cyclic local Clifford twirl gate $R = HS$ from Remark 2.1. -/
def cyclicTwirlMat : Matrix (Fin 2) (Fin 2) ℂ := hadamardMat * phaseMat
/-- Definitional expansion of `cyclicTwirlMat`: $R = HS$. -/
lemma cyclicTwirlMat_def : cyclicTwirlMat = hadamardMat * phaseMat := rfl
/-- Right unitary identity for $R = HS$ ($RR^\dagger = I_2$). -/
@[simp] lemma cyclicTwirlMat_mul_conjTranspose : cyclicTwirlMat * cyclicTwirlMatᴴ = 1 := by
  rw [cyclicTwirlMat_def, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc phaseMat, phaseMat_mul_conjTranspose, Matrix.one_mul,
    hadamardMat_conjTranspose, hadamardMat_mul_self]
/-- Left unitary identity for $R = HS$ ($R^\dagger R = I_2$). -/
@[simp] lemma cyclicTwirlMat_conjTranspose_mul : cyclicTwirlMatᴴ * cyclicTwirlMat = 1 := by
  rw [cyclicTwirlMat_def, conjTranspose_mul, hadamardMat_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc hadamardMat, hadamardMat_mul_self, Matrix.one_mul,
    phaseMat_conjTranspose_mul]
/-- The cyclic twirl gate $R = HS$ is unitary. -/
lemma cyclicTwirlMat_mem_unitaryGroup : cyclicTwirlMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    cyclicTwirlMat_mul_conjTranspose]

/-- Remark 2.1 identity $RXR^\dagger = -Y$. -/
@[simp] lemma cyclicTwirlMat_conj_pauliX :
    cyclicTwirlMat * singlePauli 1 * cyclicTwirlMatᴴ = -singlePauli 2 := by
  calc
    cyclicTwirlMat * singlePauli 1 * cyclicTwirlMatᴴ
      = hadamardMat * (phaseMat * singlePauli 1 * phaseMatᴴ) * hadamardMatᴴ := by
        simp [cyclicTwirlMat_def, Matrix.mul_assoc]
    _ = -singlePauli 2 := by rw [phaseMat_conj_pauliX, hadamardMat_conj_pauliY]

/-- Remark 2.1 identity $RYR^\dagger = -Z$. -/
@[simp] lemma cyclicTwirlMat_conj_pauliY :
    cyclicTwirlMat * singlePauli 2 * cyclicTwirlMatᴴ = -singlePauli 3 := by
  calc
    cyclicTwirlMat * singlePauli 2 * cyclicTwirlMatᴴ
      = hadamardMat * (phaseMat * singlePauli 2 * phaseMatᴴ) * hadamardMatᴴ := by
        simp [cyclicTwirlMat_def, Matrix.mul_assoc]
    _ = -singlePauli 3 := by
        rw [phaseMat_conj_pauliY, Matrix.mul_neg, Matrix.neg_mul, hadamardMat_conj_pauliX]

/-- Remark 2.1 identity $RZR^\dagger = X$. -/
@[simp] lemma cyclicTwirlMat_conj_pauliZ :
    cyclicTwirlMat * singlePauli 3 * cyclicTwirlMatᴴ = singlePauli 1 := by
  calc
    cyclicTwirlMat * singlePauli 3 * cyclicTwirlMatᴴ
      = hadamardMat * (phaseMat * singlePauli 3 * phaseMatᴴ) * hadamardMatᴴ := by
        simp [cyclicTwirlMat_def, Matrix.mul_assoc]
    _ = singlePauli 1 := by rw [phaseMat_conj_pauliZ, hadamardMat_conj_pauliZ]

/-- Conjugating $X$ by $R^2$ yields $Z$ ($R^2 X (R^2)^\dagger = Z$). -/
lemma cyclicTwirlMat_sq_conj_pauliX :
    (cyclicTwirlMat ^ 2) * singlePauli 1 * (cyclicTwirlMat ^ 2)ᴴ = singlePauli 3 := by
  calc
    (cyclicTwirlMat ^ 2) * singlePauli 1 * (cyclicTwirlMat ^ 2)ᴴ
      = cyclicTwirlMat * (cyclicTwirlMat * singlePauli 1 * cyclicTwirlMatᴴ) *
          cyclicTwirlMatᴴ := by simp [sq, conjTranspose_mul, Matrix.mul_assoc]
    _ = singlePauli 3 := by
        rw [cyclicTwirlMat_conj_pauliX, Matrix.mul_neg, Matrix.neg_mul,
          cyclicTwirlMat_conj_pauliY, neg_neg]

/-- Conjugating $Y$ by $R^2$ yields $-X$ ($R^2 Y (R^2)^\dagger = -X$). -/
lemma cyclicTwirlMat_sq_conj_pauliY :
    (cyclicTwirlMat ^ 2) * singlePauli 2 * (cyclicTwirlMat ^ 2)ᴴ = -singlePauli 1 := by
  calc
    (cyclicTwirlMat ^ 2) * singlePauli 2 * (cyclicTwirlMat ^ 2)ᴴ
      = cyclicTwirlMat * (cyclicTwirlMat * singlePauli 2 * cyclicTwirlMatᴴ) *
          cyclicTwirlMatᴴ := by simp [sq, conjTranspose_mul, Matrix.mul_assoc]
    _ = -singlePauli 1 := by
        rw [cyclicTwirlMat_conj_pauliY, Matrix.mul_neg, Matrix.neg_mul,
          cyclicTwirlMat_conj_pauliZ]

/-- Conjugating $Z$ by $R^2$ yields $-Y$ ($R^2 Z (R^2)^\dagger = -Y$). -/
lemma cyclicTwirlMat_sq_conj_pauliZ :
    (cyclicTwirlMat ^ 2) * singlePauli 3 * (cyclicTwirlMat ^ 2)ᴴ = -singlePauli 2 := by
  calc
    (cyclicTwirlMat ^ 2) * singlePauli 3 * (cyclicTwirlMat ^ 2)ᴴ
      = cyclicTwirlMat * (cyclicTwirlMat * singlePauli 3 * cyclicTwirlMatᴴ) *
          cyclicTwirlMatᴴ := by simp [sq, conjTranspose_mul, Matrix.mul_assoc]
    _ = -singlePauli 2 := by rw [cyclicTwirlMat_conj_pauliZ, cyclicTwirlMat_conj_pauliX]

/-- Remark 2.1 projective order-3 identity:
$R^3 = e^{i\pi/4} I_2 = \frac{1 + i}{\sqrt{2}} I_2$. -/
theorem cyclicTwirlMat_pow_three :
    cyclicTwirlMat ^ 3 =
      ((1 + Complex.I) / Real.sqrt 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hpow3 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [pow_succ, inv_pow, cpx_sqrt_two_sq]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_three, cyclicTwirlMat_def, hadamardMat_def, phaseMat_def, Matrix.mul_apply,
      Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring_nf <;> simp only [hpow3, hI2, hI3]
  all_goals ring

/-- Conjugation by $R^3$ is the identity on all $2 \times 2$ complex matrices, showing that $R$
has order $3$ in the projective Clifford group $\mathcal{C}_1 / U(1)$. -/
theorem cyclicTwirlMat_pow_three_conj (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (cyclicTwirlMat ^ 3) * M * (cyclicTwirlMat ^ 3)ᴴ = M := by
  have hnorm :
      star ((1 + Complex.I) / Real.sqrt 2 : ℂ) * ((1 + Complex.I) / Real.sqrt 2 : ℂ) = 1 := by
    simp only [div_eq_mul_inv, star_mul, star_add, star_one, star_inv₀, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    ring_nf; norm_num [cpx_sqrt_two_sq]
  rw [cyclicTwirlMat_pow_three, conjTranspose_smul, conjTranspose_one,
    smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul, hnorm, one_smul]

/-- Remark 2.1 projective congruence: `cyclicTwirlMat ^ 3` is projectively equal to `1`. -/
lemma areProjectivelyEq_cyclicTwirlMat_pow_three_one :
    AreProjectivelyEq (cyclicTwirlMat ^ 3) 1 := by
  refine ⟨((1 + Complex.I) / Real.sqrt 2 : ℂ), ?_, cyclicTwirlMat_pow_three⟩
  have hnorm : ‖((1 + Complex.I) / Real.sqrt 2 : ℂ)‖ ^ 2 = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow,
      Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_one, Complex.normSq_I]
    norm_num
  nlinarith [norm_nonneg ((1 + Complex.I) / Real.sqrt 2 : ℂ)]

/-- Remark 2.1 transitive action: the cyclic subgroup $\{I, R, R^2\}$ acts transitively on the
non-identity single-qubit Pauli operators $\{X, Y, Z\}$ up to sign. -/
theorem exists_cyclicTwirlMat_pow_conj_singlePauli {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (r : Fin 3) (s : Bool),
      (cyclicTwirlMat ^ (r : ℕ)) * singlePauli a * (cyclicTwirlMat ^ (r : ℕ))ᴴ =
        (if s then (-1 : ℂ) else 1) • singlePauli b := by
  fin_cases a <;> try contradiction
  · fin_cases b <;> try contradiction
    · exact ⟨0, false, by simp⟩
    · exact ⟨1, true, by simp⟩
    · exact ⟨2, false, by simp [cyclicTwirlMat_sq_conj_pauliX, -conjTranspose_pow]⟩
  · fin_cases b <;> try contradiction
    · exact ⟨2, true, by simp [cyclicTwirlMat_sq_conj_pauliY, -conjTranspose_pow]⟩
    · exact ⟨0, false, by simp⟩
    · exact ⟨1, true, by simp⟩
  · fin_cases b <;> try contradiction
    · exact ⟨1, false, by simp⟩
    · exact ⟨2, true, by simp [cyclicTwirlMat_sq_conj_pauliZ, -conjTranspose_pow]⟩
    · exact ⟨0, false, by simp⟩

/-! ### 4. Two-Qubit CNOT and SWAP Gates -/

private lemma fin_two_add_add_self (a b : Fin 2) : a + (a + b) = b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The two-qubit CNOT permutation $|a, b\rangle \mapsto |a, a \oplus b\rangle$ on
`Fin 2 → Fin 2`. -/
def cnotPerm : (Fin 2 → Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun x i := if i = 0 then x 0 else x 0 + x 1
  invFun x i := if i = 0 then x 0 else x 0 + x 1
  left_inv x := by ext i; fin_cases i <;> simp [fin_two_add_add_self]
  right_inv x := by ext i; fin_cases i <;> simp [fin_two_add_add_self]
/-- Coordinate evaluation of `cnotPerm`. -/
@[simp, grind =] lemma cnotPerm_apply (x : Fin 2 → Fin 2) (i : Fin 2) :
    cnotPerm x i = if i = 0 then x 0 else x 0 + x 1 := rfl
/-- The CNOT permutation is an involution. -/
@[simp] lemma cnotPerm_apply_cnotPerm (x : Fin 2 → Fin 2) : cnotPerm (cnotPerm x) = x :=
  cnotPerm.left_inv x

/-- The two-qubit controlled-NOT gate $\mathrm{CNOT}_{1\to 2}$ acting on
`Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ` by $|a, b\rangle \mapsto |a, a \oplus b\rangle$. -/
def cnotMat : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.of fun x y ↦ if x = cnotPerm y then 1 else 0
/-- Definitional expansion of `cnotMat`. -/
lemma cnotMat_def : cnotMat = Matrix.of fun x y ↦ if x = cnotPerm y then 1 else 0 := rfl
/-- Entrywise evaluation of `cnotMat`. -/
@[simp, grind =] lemma cnotMat_apply (x y : Fin 2 → Fin 2) :
    cnotMat x y = if x = cnotPerm y then 1 else 0 := rfl
/-- Symmetry of the CNOT basis condition. -/
lemma eq_cnotPerm_comm {x y : Fin 2 → Fin 2} : x = cnotPerm y ↔ y = cnotPerm x :=
  ⟨fun h ↦ by rw [h, cnotPerm_apply_cnotPerm], fun h ↦ by rw [h, cnotPerm_apply_cnotPerm]⟩
/-- The CNOT gate is Hermitian ($\mathrm{CNOT}^\dagger = \mathrm{CNOT}$). -/
@[simp] lemma cnotMat_conjTranspose : cnotMatᴴ = cnotMat := by
  ext x y; simp [cnotMat_apply, eq_cnotPerm_comm]
/-- The CNOT gate is an involution ($\mathrm{CNOT}^2 = I_4$). -/
@[simp] lemma cnotMat_mul_self : cnotMat * cnotMat = 1 := by
  ext x z
  simp [Matrix.mul_apply, cnotMat_apply, Matrix.one_apply, eq_cnotPerm_comm (x := x), eq_comm]
/-- The CNOT gate is unitary. -/
lemma cnotMat_mem_unitaryGroup : cnotMat ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    cnotMat_conjTranspose, cnotMat_mul_self]
/-- Conjugating a two-qubit matrix $A$ by `cnotMat` permutes its indices by `cnotPerm`. -/
lemma cnotMat_conj_apply (A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (x z : Fin 2 → Fin 2) :
    (cnotMat * A * cnotMatᴴ) x z = A (cnotPerm x) (cnotPerm z) := by
  simp [Matrix.mul_apply, cnotMat_apply, eq_cnotPerm_comm (x := x)]

/-- The SWAP permutation is an involution. -/
@[simp] lemma swapPerm_apply_swapPerm (x : Fin 2 → Fin 2) : swapPerm (swapPerm x) = x := by
  ext i; simp [swapPerm_apply]
/-- Entrywise evaluation of `swapMat`. -/
@[simp, grind =] lemma swapMat_apply (x y : Fin 2 → Fin 2) :
    swapMat x y = if x = swapPerm y then 1 else 0 := by simp [swapMat_def]
/-- Symmetry of the SWAP basis condition. -/
lemma eq_swapPerm_comm {x y : Fin 2 → Fin 2} : x = swapPerm y ↔ y = swapPerm x :=
  ⟨fun h ↦ by rw [h, swapPerm_apply_swapPerm], fun h ↦ by rw [h, swapPerm_apply_swapPerm]⟩
/-- The SWAP gate is Hermitian ($\mathrm{SWAP}^\dagger = \mathrm{SWAP}$). -/
@[simp] lemma swapMat_conjTranspose : swapMatᴴ = swapMat := by
  ext x y; simp [swapMat_apply, eq_swapPerm_comm]
/-- The SWAP gate is an involution ($\mathrm{SWAP}^2 = I_4$). -/
@[simp] lemma swapMat_mul_self : swapMat * swapMat = 1 := by
  ext x z
  simp [Matrix.mul_apply, swapMat_apply, Matrix.one_apply, eq_swapPerm_comm (x := x), eq_comm]
/-- The SWAP gate is unitary. -/
lemma swapMat_mem_unitaryGroup : swapMat ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    swapMat_conjTranspose, swapMat_mul_self]
/-- Conjugating a two-qubit matrix $A$ by `swapMat` permutes its indices by `swapPerm`. -/
lemma swapMat_conj_apply (A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (x z : Fin 2 → Fin 2) :
    (swapMat * A * swapMatᴴ) x z = A (swapPerm x) (swapPerm z) := by
  simp [Matrix.mul_apply, swapMat_apply, eq_swapPerm_comm (x := x)]
/-- Conjugating a two-qubit Pauli string $\sigma_\nu$ by `swapMat` exchanges the two sites. -/
lemma swapMat_conj_pauliString (ν : Fin 2 → Fin 4) :
    swapMat * pauliString ν * swapMatᴴ = pauliString (ν ∘ Equiv.swap 0 1) := by
  ext x z; rw [swapMat_conj_apply]
  simp [pauliString_apply, swapPerm_apply, Fin.prod_univ_two, mul_comm]

end Papers.arxiv_2608_18536
