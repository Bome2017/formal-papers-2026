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

public import Papers.arxiv_2608_18536.PauliOps

import Mathlib.Tactic.Positivity

/-!
# Clifford Group Conjugation Calculus, CNOT/SWAP Gates, and Weight-1 Dichotomy

This module develops the $n$-qubit Clifford group conjugation calculus, closure properties under
multiplication, adjoint, and global phase, tensor products of single-qubit Clifford gates,
Clifford membership for $\mathrm{CNOT}$ and $\mathrm{SWAP}$, the entangling Clifford predicate
`IsEntanglingClifford2`, and the Lemma 2.2 weight-1 commutation dichotomy for Emile Anand, Elia
Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford
Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.cliffordConjIndex`,
  `Papers.arxiv_2608_18536.cliffordConjSign`, `Papers.arxiv_2608_18536.IsClifford.mul`,
  `Papers.arxiv_2608_18536.IsClifford.conjTranspose`: Clifford group closure and signed
  permutation action on Pauli strings.
* `Papers.arxiv_2608_18536.IsCliffordSingle.piKronecker`,
  `Papers.arxiv_2608_18536.isClifford_swapMat`,
  `Papers.arxiv_2608_18536.isClifford_cnotMat`: Clifford membership for tensor products, SWAP,
  and CNOT.
* `Papers.arxiv_2608_18536.IsEntanglingClifford2`,
  `Papers.arxiv_2608_18536.isEntanglingClifford2_cnotMat`,
  `Papers.arxiv_2608_18536.cliffordConjIndex_zero_left_dichotomy_of_weight_one`: entangling
  two-qubit Clifford gates and Lemma 2.2 weight-1 commutation dichotomy.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.1 (lines 125–128): `IsClifford` closure, `IsCliffordSingle`, `isClifford_cnotMat`.
  - Section 2.2, Lemma 2.2 proof (`\label{lem:K'-reversible}`, lines 493–497):
    `IsEntanglingClifford2`, `cliffordConjIndex_zero_left_dichotomy_of_weight_one`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix

namespace Papers.arxiv_2608_18536

variable {n : ℕ}

/-! ### 1. Pauli Group and Clifford Group Conjugation Calculus -/

/-- Every Pauli string $\sigma_\nu$ belongs to the Pauli group $\mathcal{P}_n$. -/
lemma isPauliGroupElem_pauliString (ν : Fin n → Fin 4) : IsPauliGroupElem (pauliString ν) :=
  ⟨0, ν, by simp⟩

/-- The identity matrix belongs to the Pauli group $\mathcal{P}_n$. -/
lemma isPauliGroupElem_one : IsPauliGroupElem (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  ⟨0, 0, by simp⟩

/-- Right unitary identity $UU^\dagger = I$ for a Clifford operator $U$. -/
lemma IsClifford.mul_conjTranspose {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) : U * Uᴴ = 1 := by
  simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU.1

/-- Left unitary identity $U^\dagger U = I$ for a Clifford operator $U$. -/
lemma IsClifford.conjTranspose_mul {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) : Uᴴ * U = 1 := by
  simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU.1

/-- The identity matrix belongs to the $n$-qubit Clifford group. -/
lemma isClifford_one : IsClifford (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  ⟨by simp, fun ν ↦ ⟨false, ν, by simp⟩⟩

/-- The $n$-qubit Clifford group is closed under matrix multiplication. -/
lemma IsClifford.mul {U V : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun ν ↦ ?_⟩
  obtain ⟨s₁, μ₁, h₁⟩ := hV.2 ν; obtain ⟨s₂, μ₂, h₂⟩ := hU.2 μ₁
  refine ⟨xor s₁ s₂, μ₂, ?_⟩
  calc
    (U * V) * pauliString ν * (U * V)ᴴ
      = U * (V * pauliString ν * Vᴴ) * Uᴴ := by simp [Matrix.mul_assoc]
    _ = (if s₁ then (-1 : ℂ) else 1) • (U * pauliString μ₁ * Uᴴ) := by
        rw [h₁, Matrix.mul_smul, Matrix.smul_mul]
    _ = (if xor s₁ s₂ then (-1 : ℂ) else 1) • pauliString μ₂ := by
        rw [h₂, smul_smul]; congr 1; cases s₁ <;> cases s₂ <;> simp

/-- The $n$-qubit Clifford group is closed under multiplication by any unit-norm complex phase
$z \in U(1)$. -/
lemma IsClifford.smul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1)
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : IsClifford U) :
    IsClifford (z • U) := by
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  refine ⟨?_, fun ν ↦ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_smul,
      smul_mul_smul_comm, hzz, one_smul]
    exact hU.mul_conjTranspose
  · obtain ⟨s, μ, h⟩ := hU.2 ν
    refine ⟨s, μ, ?_⟩
    rw [conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      hzz, one_smul, h]

/-- The conjugated Pauli index string $\mu \in \{0, 1, 2, 3\}^n$ such that
$U \sigma_\nu U^\dagger = \pm \sigma_\mu$ when $U \in \mathcal{C}_n$. -/
def cliffordConjIndex (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (ν : Fin n → Fin 4) : Fin n → Fin 4 :=
  if h : ∃ (s : Bool) (μ : Fin n → Fin 4),
      U * pauliString ν * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString μ then
    h.choose_spec.choose
  else ν

/-- The sign $s \in \mathrm{Bool}$ such that
$U \sigma_\nu U^\dagger = (-1)^s \sigma_{\mathrm{cliffordConjIndex}(U, \nu)}$ when
$U \in \mathcal{C}_n$. -/
def cliffordConjSign (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (ν : Fin n → Fin 4) : Bool :=
  if h : ∃ (s : Bool) (μ : Fin n → Fin 4),
      U * pauliString ν * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString μ then
    h.choose
  else false

/-- Fundamental conjugation equation for a Clifford operator $U$:
$U \sigma_\nu U^\dagger = (-1)^{\mathrm{cliffordConjSign}(U, \nu)}
\sigma_{\mathrm{cliffordConjIndex}(U, \nu)}$. -/
lemma IsClifford.conj_pauliString {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) (ν : Fin n → Fin 4) :
    U * pauliString ν * Uᴴ =
      (if cliffordConjSign U ν then (-1 : ℂ) else 1) •
        pauliString (cliffordConjIndex U ν) := by
  have h := hU.2 ν
  simp only [cliffordConjSign, cliffordConjIndex, h, ↓reduceDIte]
  exact h.choose_spec.choose_spec

/-- Uniqueness characterization of `cliffordConjSign` and `cliffordConjIndex`. -/
lemma IsClifford.cliffordConj_eq_of_eq {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) {ν μ : Fin n → Fin 4} {s : Bool}
    (h : U * pauliString ν * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString μ) :
    cliffordConjSign U ν = s ∧ cliffordConjIndex U ν = μ :=
  signed_pauliString_inj ((hU.conj_pauliString ν).symm.trans h)

/-- Every Clifford operator fixes the identity Pauli index $0^n$. -/
@[simp] lemma cliffordConjIndex_zero {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) : cliffordConjIndex U 0 = 0 := by
  have h : U * pauliString 0 * Uᴴ = (if false then (-1 : ℂ) else 1) • pauliString 0 := by
    rw [pauliString_zero, Matrix.mul_one, hU.mul_conjTranspose]; simp
  exact (hU.cliffordConj_eq_of_eq h).2

/-- Every Clifford operator has trivial sign (`false`) on the identity Pauli index $0^n$. -/
@[simp] lemma cliffordConjSign_zero {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) : cliffordConjSign U 0 = false := by
  have h : U * pauliString 0 * Uᴴ = (if false then (-1 : ℂ) else 1) • pauliString 0 := by
    rw [pauliString_zero, Matrix.mul_one, hU.mul_conjTranspose]; simp
  exact (hU.cliffordConj_eq_of_eq h).1

/-- For a Clifford operator $U$, `cliffordConjIndex U` is injective on `Fin n → Fin 4`. -/
lemma cliffordConjIndex_injective {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) : Function.Injective (cliffordConjIndex U) := by
  intro ν₁ ν₂ hμ
  have h1 := hU.conj_pauliString ν₁; have h2 := hU.conj_pauliString ν₂; rw [← hμ] at h2
  have h1' : pauliString (cliffordConjIndex U ν₁) =
      (if cliffordConjSign U ν₁ then (-1 : ℂ) else 1) • (U * pauliString ν₁ * Uᴴ) := by
    rw [h1, smul_smul]; cases cliffordConjSign U ν₁ <;> simp
  have h2' : pauliString (cliffordConjIndex U ν₁) =
      (if cliffordConjSign U ν₂ then (-1 : ℂ) else 1) • (U * pauliString ν₂ * Uᴴ) := by
    rw [h2, smul_smul]; cases cliffordConjSign U ν₂ <;> simp
  have heq := congrArg (fun M ↦ Uᴴ * M * U) (h1'.symm.trans h2')
  have hcancel (ν : Fin n → Fin 4) : Uᴴ * (U * pauliString ν * Uᴴ) * U = pauliString ν := by
    calc
      Uᴴ * (U * pauliString ν * Uᴴ) * U
        = (Uᴴ * U) * pauliString ν * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = pauliString ν := by simp [hU.conjTranspose_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hcancel] at heq
  exact (signed_pauliString_inj heq).2

/-- For a Clifford operator $U$, `cliffordConjIndex U` is surjective on `Fin n → Fin 4`. -/
lemma cliffordConjIndex_surjective {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) : Function.Surjective (cliffordConjIndex U) :=
  Finite.surjective_of_injective (cliffordConjIndex_injective hU)

/-- For a Clifford operator $U$, `cliffordConjIndex U` is a bijection on `Fin n → Fin 4`. -/
lemma cliffordConjIndex_bijective {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) : Function.Bijective (cliffordConjIndex U) :=
  ⟨cliffordConjIndex_injective hU, cliffordConjIndex_surjective hU⟩

/-- For a Clifford operator $U$,
$\mathrm{cliffordConjIndex}(U, \nu) = 0 \leftrightarrow \nu = 0$. -/
@[simp] lemma cliffordConjIndex_eq_zero_iff {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) {ν : Fin n → Fin 4} : cliffordConjIndex U ν = 0 ↔ ν = 0 := by
  conv_lhs => rw [← cliffordConjIndex_zero hU]
  exact (cliffordConjIndex_injective hU).eq_iff

private lemma conjTranspose_conj_pauliString_aux {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) (ν : Fin n → Fin 4) :
    Uᴴ * pauliString (cliffordConjIndex U ν) * (Uᴴ)ᴴ =
      (if cliffordConjSign U ν then (-1 : ℂ) else 1) • pauliString ν := by
  have h1 := congrArg (fun M ↦ Uᴴ * M * U) (hU.conj_pauliString ν)
  have hcancel : Uᴴ * (U * pauliString ν * Uᴴ) * U = pauliString ν := by
    calc
      Uᴴ * (U * pauliString ν * Uᴴ) * U
        = (Uᴴ * U) * pauliString ν * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = pauliString ν := by simp [hU.conjTranspose_mul]
  rw [hcancel, Matrix.mul_smul, Matrix.smul_mul] at h1
  rw [conjTranspose_conjTranspose, h1, smul_smul]
  cases cliffordConjSign U ν <;> simp

/-- The $n$-qubit Clifford group is closed under conjugate transpose
($U^\dagger \in \mathcal{C}_n$). -/
lemma IsClifford.conjTranspose {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) : IsClifford Uᴴ := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact hU.conjTranspose_mul
  · obtain ⟨ν, rfl⟩ := cliffordConjIndex_surjective hU μ
    exact ⟨cliffordConjSign U ν, ν, conjTranspose_conj_pauliString_aux hU ν⟩

/-- Left inverse relation between `cliffordConjIndex Uᴴ` and `cliffordConjIndex U`. -/
@[simp] lemma cliffordConjIndex_conjTranspose_apply
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : IsClifford U) (ν : Fin n → Fin 4) :
    cliffordConjIndex Uᴴ (cliffordConjIndex U ν) = ν :=
  (hU.conjTranspose.cliffordConj_eq_of_eq (conjTranspose_conj_pauliString_aux hU ν)).2

/-- Right inverse relation between `cliffordConjIndex U` and `cliffordConjIndex Uᴴ`. -/
@[simp] lemma cliffordConjIndex_apply_conjTranspose
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : IsClifford U) (μ : Fin n → Fin 4) :
    cliffordConjIndex U (cliffordConjIndex Uᴴ μ) = μ := by
  have h := cliffordConjIndex_conjTranspose_apply hU.conjTranspose μ
  rwa [conjTranspose_conjTranspose] at h

/-- Composition law for `cliffordConjIndex (U * V)`. -/
lemma cliffordConjIndex_mul {U V : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) (hV : IsClifford V) (ν : Fin n → Fin 4) :
    cliffordConjIndex (U * V) ν = cliffordConjIndex U (cliffordConjIndex V ν) := by
  have h :
      (U * V) * pauliString ν * (U * V)ᴴ =
        (if xor (cliffordConjSign V ν) (cliffordConjSign U (cliffordConjIndex V ν))
          then (-1 : ℂ) else 1) •
          pauliString (cliffordConjIndex U (cliffordConjIndex V ν)) := by
    calc
      (U * V) * pauliString ν * (U * V)ᴴ
        = U * (V * pauliString ν * Vᴴ) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = (if cliffordConjSign V ν then (-1 : ℂ) else 1) •
            (U * pauliString (cliffordConjIndex V ν) * Uᴴ) := by
          rw [hV.conj_pauliString ν, Matrix.mul_smul, Matrix.smul_mul]
      _ = (if xor (cliffordConjSign V ν) (cliffordConjSign U (cliffordConjIndex V ν))
            then (-1 : ℂ) else 1) •
            pauliString (cliffordConjIndex U (cliffordConjIndex V ν)) := by
          rw [hU.conj_pauliString, smul_smul]; congr 1
          cases cliffordConjSign V ν <;>
            cases cliffordConjSign U (cliffordConjIndex V ν) <;> simp
  exact ((hU.mul hV).cliffordConj_eq_of_eq h).2

/-- Trace of $\sigma_\mu (U \sigma_\nu U^\dagger)$ for $U \in \mathcal{C}_n$. -/
lemma trace_pauliString_mul_conj_pauliString {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : IsClifford U) (μ ν : Fin n → Fin 4) :
    (pauliString μ * (U * pauliString ν * Uᴴ)).trace =
      if cliffordConjIndex U ν = μ then
        (if cliffordConjSign U ν then (-1 : ℂ) else 1) * (2 : ℂ) ^ n
      else 0 := by
  rw [hU.conj_pauliString ν, mul_smul_comm, trace_smul, trace_pauliString_mul_pauliString,
    smul_eq_mul]
  by_cases h : cliffordConjIndex U ν = μ
  · rw [h]; simp
  · simp [h, Ne.symm h]

/-! ### 2. Concrete Clifford Gates and Tensor Products -/

/-- Every single-qubit Pauli matrix belongs to $\mathcal{C}_1$. -/
lemma isCliffordSingle_singlePauli (a : Fin 4) : IsCliffordSingle (singlePauli a) :=
  ⟨singlePauli_mem_unitaryGroup a, fun b ↦
    ⟨decide (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b), b, singlePauli_conj_singlePauli a b⟩⟩

/-- The Hadamard gate $H$ belongs to $\mathcal{C}_1$. -/
lemma isCliffordSingle_hadamardMat : IsCliffordSingle hadamardMat := by
  refine ⟨hadamardMat_mem_unitaryGroup, fun a ↦ ?_⟩; fin_cases a
  · exact ⟨false, 0, by simp⟩
  · exact ⟨false, 3, by simp [hadamardMat_conj_pauliX, -hadamardMat_conjTranspose]⟩
  · exact ⟨true, 2, by simp [hadamardMat_conj_pauliY, -hadamardMat_conjTranspose]⟩
  · exact ⟨false, 1, by simp [hadamardMat_conj_pauliZ, -hadamardMat_conjTranspose]⟩

/-- The phase gate $S$ belongs to $\mathcal{C}_1$. -/
lemma isCliffordSingle_phaseMat : IsCliffordSingle phaseMat := by
  refine ⟨phaseMat_mem_unitaryGroup, fun a ↦ ?_⟩; fin_cases a
  · exact ⟨false, 0, by simp⟩
  · exact ⟨false, 2, by simp⟩
  · exact ⟨true, 1, by simp⟩
  · exact ⟨false, 3, by simp⟩

/-- The cyclic twirl gate $R = HS$ belongs to $\mathcal{C}_1$. -/
lemma isCliffordSingle_cyclicTwirlMat : IsCliffordSingle cyclicTwirlMat := by
  refine ⟨cyclicTwirlMat_mem_unitaryGroup, fun a ↦ ?_⟩; fin_cases a
  · exact ⟨false, 0, by simp⟩
  · exact ⟨true, 2, by simp⟩
  · exact ⟨true, 3, by simp⟩
  · exact ⟨false, 1, by simp⟩

private lemma exists_bool_prod_sign {ι : Type*} [Fintype ι] (s : ι → Bool) :
    ∃ b : Bool, (∏ i : ι, (if s i then (-1 : ℂ) else 1)) = if b then (-1 : ℂ) else 1 := by
  classical
  refine Finset.prod_induction (fun i ↦ if s i then (-1 : ℂ) else 1)
    (fun c ↦ ∃ b : Bool, c = if b then (-1 : ℂ) else 1) ?_ ⟨false, by simp⟩ ?_
  · rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩; exact ⟨xor b₁ b₂, by cases b₁ <;> cases b₂ <;> simp⟩
  · intro i _; exact ⟨s i, rfl⟩

private lemma piKronecker_smul {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (M : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.piKronecker (fun i ↦ c i • M i) = (∏ i : ι, c i) • Matrix.piKronecker M := by
  ext x y; simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]

/-- Any multi-factor Kronecker product $\bigotimes_{i=1}^n U_i$ of single-qubit Clifford gates
belongs to the $n$-qubit Clifford group $\mathcal{C}_n$. -/
theorem IsCliffordSingle.piKronecker {U : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ i, IsCliffordSingle (U i)) : IsClifford (Matrix.piKronecker U) := by
  have hunit (i : Fin n) : U i * (U i)ᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using (hU i).1
  refine ⟨?_, fun ν ↦ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    simp [hunit]
  · choose s μ hconj using fun i ↦ (hU i).2 (ν i)
    obtain ⟨b, hb⟩ := exists_bool_prod_sign s
    refine ⟨b, μ, ?_⟩
    calc
      Matrix.piKronecker U * pauliString ν * (Matrix.piKronecker U)ᴴ
        = Matrix.piKronecker (fun i ↦ U i * singlePauli (ν i) * (U i)ᴴ) := by
          simp [pauliString_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
      _ = Matrix.piKronecker (fun i ↦ (if s i then (-1 : ℂ) else 1) • singlePauli (μ i)) := by
          congr 1; funext i; exact hconj i
      _ = (if b then (-1 : ℂ) else 1) • pauliString μ := by
          rw [piKronecker_smul, hb, pauliString_def]

/-- Every $n$-qubit Pauli string $\sigma_\nu$ belongs to $\mathcal{C}_n$. -/
lemma isClifford_pauliString (ν : Fin n → Fin 4) : IsClifford (pauliString ν) :=
  IsCliffordSingle.piKronecker fun i ↦ isCliffordSingle_singlePauli (ν i)

/-- The two-qubit SWAP gate belongs to $\mathcal{C}_2$. -/
lemma isClifford_swapMat : IsClifford swapMat :=
  ⟨swapMat_mem_unitaryGroup, fun ν ↦
    ⟨false, ν ∘ Equiv.swap 0 1, by simp [swapMat_conj_pauliString, -swapMat_conjTranspose]⟩⟩

/-- Conjugating a Pauli string by `swapMat` permutes its `cliffordConjIndex` by
`Equiv.swap 0 1`. -/
@[simp] lemma cliffordConjIndex_swapMat (ν : Fin 2 → Fin 4) :
    cliffordConjIndex swapMat ν = ν ∘ Equiv.swap 0 1 := by
  have h : swapMat * pauliString ν * swapMatᴴ =
      (if false then (-1 : ℂ) else 1) • pauliString (ν ∘ Equiv.swap 0 1) := by
    simp [swapMat_conj_pauliString, -swapMat_conjTranspose]
  exact (isClifford_swapMat.cliffordConj_eq_of_eq h).2

private lemma cnotMat_conj_pair_eq {a b c d : Fin 4} {s : Bool}
    (h : ∀ x₀ x₁ z₀ z₁ : Fin 2,
      singlePauli a x₀ z₀ * singlePauli b (x₀ + x₁) (z₀ + z₁) =
        (if s then (-1 : ℂ) else 1) * (singlePauli c x₀ z₀ * singlePauli d x₁ z₁)) :
    cnotMat * pauliString ![a, b] * cnotMatᴴ =
      (if s then (-1 : ℂ) else 1) • pauliString ![c, d] := by
  ext x z; rw [cnotMat_conj_apply]
  simpa [pauliString_apply, Fin.prod_univ_two, cnotPerm_apply] using h (x 0) (x 1) (z 0) (z 1)

/-- Conjugating $I \otimes Z = \sigma_{(0, 3)}$ by $\mathrm{CNOT}_{1\to 2}$ produces
$Z \otimes Z$. -/
lemma cnotMat_conj_pauliString_zero_three :
    cnotMat * pauliString ![0, 3] * cnotMatᴴ = pauliString ![3, 3] := by
  simpa using (cnotMat_conj_pair_eq (a := 0) (b := 3) (c := 3) (d := 3) (s := false)
    fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;>
        simp [singlePauli_def])

/-- Conjugating $X \otimes I = \sigma_{(1, 0)}$ by $\mathrm{CNOT}_{1\to 2}$ produces
$X \otimes X$. -/
lemma cnotMat_conj_pauliString_one_zero :
    cnotMat * pauliString ![1, 0] * cnotMatᴴ = pauliString ![1, 1] := by
  simpa using (cnotMat_conj_pair_eq (a := 1) (b := 0) (c := 1) (d := 1) (s := false)
    fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;>
        simp [singlePauli_def])

private lemma exists_cnotMat_conj_pair (a b : Fin 4) :
    ∃ (s : Bool) (μ : Fin 2 → Fin 4),
      cnotMat * pauliString ![a, b] * cnotMatᴴ =
        (if s then (-1 : ℂ) else 1) • pauliString μ := by
  fin_cases a <;> fin_cases b
  · exact ⟨false, ![0, 0], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![0, 1], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![3, 2], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![3, 3], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![1, 1], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;>
        simp [singlePauli_def]⟩
  · exact ⟨false, ![1, 0], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![2, 3], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨true, ![2, 2], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![2, 1], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;>
        simp [singlePauli_def]⟩
  · exact ⟨false, ![2, 0], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨true, ![1, 3], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![1, 2], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![3, 0], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![3, 1], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![0, 2], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩
  · exact ⟨false, ![0, 3], cnotMat_conj_pair_eq fun x₀ x₁ z₀ z₁ ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases z₀ <;> fin_cases z₁ <;> simp [singlePauli_def]⟩

/-- The two-qubit controlled-NOT gate $\mathrm{CNOT}_{1\to 2}$ belongs to $\mathcal{C}_2$. -/
theorem isClifford_cnotMat : IsClifford cnotMat := by
  refine ⟨cnotMat_mem_unitaryGroup, fun ν ↦ ?_⟩
  have hν : ν = ![ν 0, ν 1] := by ext i; fin_cases i <;> rfl
  rw [hν]; exact exists_cnotMat_conj_pair (ν 0) (ν 1)

/-! ### 3. Entangling Clifford Gates, Skolem–Noether, and Lemma 2.2 Dichotomy -/

/-- A two-qubit Clifford gate $U \in \mathcal{C}_2$ is entangling if it maps at least one
weight-$1$ Pauli string to a weight-$2$ Pauli string. -/
def IsEntanglingClifford2 (U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) : Prop :=
  IsClifford U ∧
    ∃ ν : Fin 2 → Fin 4, pauliWeight ν = 1 ∧ pauliWeight (cliffordConjIndex U ν) = 2

/-- Unfolding characterization of `IsEntanglingClifford2`. -/
@[simp, grind =]
lemma isEntanglingClifford2_iff (U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    IsEntanglingClifford2 U ↔
      IsClifford U ∧
        ∃ ν : Fin 2 → Fin 4, pauliWeight ν = 1 ∧ pauliWeight (cliffordConjIndex U ν) = 2 :=
  Iff.rfl

/-- For $U \in \mathcal{C}_2$, $U$ is entangling iff it does not preserve weight-$1$ Paulis. -/
theorem isEntanglingClifford2_iff_not_forall_weight_one
    {U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ} (hU : IsClifford U) :
    IsEntanglingClifford2 U ↔
      ¬ ∀ ν : Fin 2 → Fin 4, pauliWeight ν = 1 → pauliWeight (cliffordConjIndex U ν) = 1 := by
  rw [isEntanglingClifford2_iff, and_iff_right hU, not_forall]
  refine ⟨fun ⟨ν, h1, h2⟩ ↦ ⟨ν, fun h ↦ by have := h h1; omega⟩, fun ⟨ν, h⟩ ↦ ?_⟩
  rw [not_imp] at h; rcases h with ⟨h1, hne1⟩
  have hν0 : ν ≠ 0 := one_le_pauliWeight_iff.mp (by omega)
  have hμ0 : cliffordConjIndex U ν ≠ 0 := (cliffordConjIndex_eq_zero_iff hU).not.mpr hν0
  rcases pauliWeight_eq_one_or_two_of_ne_zero hμ0 with hμ1 | hμ2
  · exact (hne1 hμ1).elim
  · exact ⟨ν, h1, hμ2⟩

/-- The SWAP gate preserves the weight of every two-qubit Pauli string. -/
@[simp] lemma pauliWeight_comp_swap (ν : Fin 2 → Fin 4) :
    pauliWeight (ν ∘ Equiv.swap 0 1) = pauliWeight ν := by
  simp [pauliWeight_def, pauliSupport_def, Finset.card_filter, Fin.sum_univ_two, add_comm]

/-- The controlled-NOT gate $\mathrm{CNOT}_{1\to 2}$ is entangling (`IsEntanglingClifford2`). -/
theorem isEntanglingClifford2_cnotMat : IsEntanglingClifford2 cnotMat := by
  refine ⟨isClifford_cnotMat, ![0, 3], by decide, ?_⟩
  have h :
      cnotMat * pauliString ![0, 3] * cnotMatᴴ =
        (if false then (-1 : ℂ) else 1) • pauliString ![3, 3] := by
    simp [cnotMat_conj_pauliString_zero_three, -cnotMat_conjTranspose]
  rw [(isClifford_cnotMat.cliffordConj_eq_of_eq h).2]
  decide

/-- Lemma 2.2 commutation dichotomy (`arxiv_ver.tex` lines 493–497): if a two-qubit Clifford
$U \in \mathcal{C}_2$ maps every $\sigma_0 \otimes \sigma_a$ ($a \ne 0$) to weight $1$, then either
all images have $\alpha_a = 0$ or all have $\beta_a = 0$. -/
theorem cliffordConjIndex_zero_left_dichotomy_of_weight_one
    {U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ} (hU : IsClifford U)
    (hw : ∀ a : Fin 4, a ≠ 0 → pauliWeight (cliffordConjIndex U ![0, a]) = 1) :
    (∀ a : Fin 4, a ≠ 0 → cliffordConjIndex U ![0, a] 0 = 0) ∨
      (∀ a : Fin 4, a ≠ 0 → cliffordConjIndex U ![0, a] 1 = 0) := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨⟨a, ha0, ha⟩, ⟨b, hb0, hb⟩⟩
  have hμa_eq : cliffordConjIndex U ![0, a] =
      ![cliffordConjIndex U ![0, a] 0, cliffordConjIndex U ![0, a] 1] := by
    ext i; fin_cases i <;> rfl
  have hμb_eq : cliffordConjIndex U ![0, b] =
      ![cliffordConjIndex U ![0, b] 0, cliffordConjIndex U ![0, b] 1] := by
    ext i; fin_cases i <;> rfl
  have hwa := hw a ha0; rw [hμa_eq, pauliWeight_pair] at hwa
  have ha1 : cliffordConjIndex U ![0, a] 1 = 0 := by by_contra hne; simp [ha, hne] at hwa
  have hwb := hw b hb0; rw [hμb_eq, pauliWeight_pair] at hwb
  have hb1 : cliffordConjIndex U ![0, b] 0 = 0 := by by_contra hne; simp [hb, hne] at hwb
  have hab : a ≠ b := fun heq ↦ ha (heq ▸ hb1)
  have hcomm_img :
      pauliString (cliffordConjIndex U ![0, a]) * pauliString (cliffordConjIndex U ![0, b]) =
        pauliString (cliffordConjIndex U ![0, b]) * pauliString (cliffordConjIndex U ![0, a]) := by
    rw [pauliString_mul_pauliString, pauliString_mul_pauliString]
    congr 1; funext i; fin_cases i
    · simp [hb1]
    · simp [ha1]
  have hcomm_conj :
      (U * pauliString ![0, a] * Uᴴ) * (U * pauliString ![0, b] * Uᴴ) =
        (U * pauliString ![0, b] * Uᴴ) * (U * pauliString ![0, a] * Uᴴ) := by
    rw [hU.conj_pauliString ![0, a], hU.conj_pauliString ![0, b],
      smul_mul_smul_comm, hcomm_img, smul_mul_smul_comm, mul_comm]
  have hmul (x y : Fin 4) :
      (U * pauliString ![0, x] * Uᴴ) * (U * pauliString ![0, y] * Uᴴ) =
        U * (pauliString ![0, x] * pauliString ![0, y]) * Uᴴ := by
    calc
      (U * pauliString ![0, x] * Uᴴ) * (U * pauliString ![0, y] * Uᴴ)
        = U * pauliString ![0, x] * (Uᴴ * U) * pauliString ![0, y] * Uᴴ := by
          simp [Matrix.mul_assoc]
      _ = U * (pauliString ![0, x] * pauliString ![0, y]) * Uᴴ := by
          simp [hU.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmul a b, hmul b a] at hcomm_conj
  have hcancel (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
      Uᴴ * (U * M * Uᴴ) * U = M := by
    calc
      Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = M := by simp [hU.conjTranspose_mul]
  have hcomm_pauli :
      pauliString ![0, a] * pauliString ![0, b] =
        pauliString ![0, b] * pauliString ![0, a] := by
    have h := congrArg (fun M ↦ Uᴴ * M * U) hcomm_conj
    rw [hcancel (pauliString ![0, a] * pauliString ![0, b]),
      hcancel (pauliString ![0, b] * pauliString ![0, a])] at h
    exact h
  have hanti_single : singlePauli a * singlePauli b = -(singlePauli b * singlePauli a) :=
    singlePauli_mul_eq_neg_mul_of_ne ha0 hb0 hab
  have hcomm_single : singlePauli a * singlePauli b = singlePauli b * singlePauli a := by
    ext r s
    have hentry := congr_fun₂ hcomm_pauli ![(0 : Fin 2), r] ![(0 : Fin 2), s]
    simpa [pauliString_mul_pauliString, Matrix.piKronecker_apply, Fin.prod_univ_two] using hentry
  have hzero : (2 : ℂ) • (singlePauli b * singlePauli a) = 0 := by
    calc
      (2 : ℂ) • (singlePauli b * singlePauli a)
        = singlePauli a * singlePauli b + singlePauli b * singlePauli a := by
          rw [two_smul]; congr 1; exact hcomm_single.symm
      _ = 0 := by rw [hanti_single, neg_add_cancel]
  have hba : singlePauli b * singlePauli a = 0 :=
    (smul_eq_zero.mp hzero).resolve_left two_ne_zero
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    calc
      (1 : Matrix (Fin 2) (Fin 2) ℂ)
        = singlePauli b * (singlePauli b * singlePauli a) * singlePauli a := by
          rw [← Matrix.mul_assoc, singlePauli_mul_self, Matrix.one_mul, singlePauli_mul_self]
      _ = 0 := by rw [hba, Matrix.mul_zero, Matrix.zero_mul]
  exact one_ne_zero (congr_fun₂ hone 0 0)

end Papers.arxiv_2608_18536
