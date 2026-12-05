module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Andrea Zecchi, Claudio Sanavio,
   Luca Cappelli, Simona Perotto, Alessandro Roggero, Sauro Succi, "Block encoding of sparse
   matrices with a periodic diagonal structure", arXiv:2602.10589 (v1),
   https://arxiv.org/abs/2602.10589v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10589.ShiftAndPeriodicBanded

/-!
# Block Encoding of Periodic Banded Matrices (Section 3)

This module formalizes Section 3 of Zecchi et al., *Block encoding of sparse matrices with a
periodic diagonal structure* (`arXiv:2602.10589v1`), covering:

- Sparse banded Toeplitz-with-wrap-around periodic-diagonal matrices
  $M = \alpha_0 C(\omega, \phi) + \alpha_1 L + \alpha_2 R + \alpha_3 I$
  (`eq:matM`, `eq:M_dec_I`, `eq:325`), the 3-ancilla LCU block-encoding circuit (`fig:lc_circuit`),
  existential `PREP` construction, signed LCU extension for arbitrary real coefficients, and
  tridiagonal corner-zeroing (`main.tex` line 347).
- The concrete two-qubit example $n = 2, \omega = \pi / 2, \mathrm{PREP} = H \otimes H$
  (`eq:Mexample`).

## Main declarations

- `Papers.arxiv_2602_10589.periodicBandedMat`,
  `Papers.arxiv_2602_10589.periodicBandedCircuit`,
  `Papers.arxiv_2602_10589.periodicBandedCircuit_isBlockEncoding`,
  `Papers.arxiv_2602_10589.signedPeriodicBandedCircuit_isBlockEncoding`,
  `Papers.arxiv_2602_10589.tridiagonalPeriodicBandedMat`: 3-ancilla LCU block encodings
  of periodic-diagonal and corner-zeroed tridiagonal banded matrices (`eq:matM`, `eq:M_dec_I`,
  `fig:lc_circuit`).
- `Papers.arxiv_2602_10589.exampleTwoQubitMat`,
  `Papers.arxiv_2602_10589.exampleTwoQubitMat_eq_explicit`,
  `Papers.arxiv_2602_10589.exampleTwoQubitCircuit_isBlockEncoding`: concrete
  $n = 2, \omega = \pi / 2$ example (`eq:Mexample`).

## Source correspondence

- `main.tex` (`arXiv:2602.10589v1`):
  - Section 3 (`\label{sec:be_sparse}`, `\eqref{eq:matM}`–`\eqref{eq:Mexample}`,
    Figure `\ref{fig:lc_circuit}`)

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2602_10589

open scoped Matrix Kronecker

/-! ### 1. Banded periodic-diagonal matrix and 3-ancilla LCU (`eq:matM`, `fig:lc_circuit`) -/

/-- Real banded Toeplitz-with-wrap-around matrix with periodic sinusoidal diagonal
(`eq:matM`, `eq:M_dec_I`, `eq:325`):
$M = \alpha_0 C(\omega, \phi) + \alpha_1 L + \alpha_2 R + \alpha_3 I$. -/
noncomputable def periodicBandedMat (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  α₀ • cosDiagMat n ω φ + α₁ • leftShiftMat n + α₂ • rightShiftMat n + α₃ • 1

/-- Complex-lifted banded periodic-diagonal matrix
$M \in \mathbb{C}^{2^n \times 2^n}$ (`eq:M_dec_I`). -/
noncomputable def periodicBandedMatC (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (periodicBandedMat n ω φ α₀ α₁ α₂ α₃).map Complex.ofReal

/-- Definitional expansion of `periodicBandedMatC`. -/
theorem periodicBandedMatC_def (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) :
    periodicBandedMatC n ω φ α₀ α₁ α₂ α₃ =
      (periodicBandedMat n ω φ α₀ α₁ α₂ α₃).map Complex.ofReal :=
  rfl

/-- LCU decomposition of `periodicBandedMatC` (`eq:M_dec_I`):
$M = \alpha_0 C(\omega, \phi) + \alpha_1 L + \alpha_2 R + \alpha_3 I$. -/
theorem periodicBandedMatC_eq_lcu (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) :
    periodicBandedMatC n ω φ α₀ α₁ α₂ α₃ =
      (α₀ : ℂ) • cosDiagMatC n ω φ + (α₁ : ℂ) • leftShiftMatC n +
        (α₂ : ℂ) • rightShiftMatC n + (α₃ : ℂ) • 1 := by
  ext i j
  rw [cosDiagMatC_def n ω φ]
  simp only [periodicBandedMatC, periodicBandedMat, leftShiftMatC_apply, rightShiftMatC_apply,
    Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, cosDiagMat_apply, leftShiftMat_apply,
    rightShiftMat_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Diagonal entries of `periodicBandedMat` (`eq:325`):
$M_{ii} = \alpha_0 \cos(i\omega + \phi) + \alpha_3$. -/
theorem periodicBandedMat_diag_apply (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) (hn : 1 ≤ n)
    (i : Fin (2 ^ n)) :
    periodicBandedMat n ω φ α₀ α₁ α₂ α₃ i i =
      α₀ * Real.cos ((i.val : ℝ) * ω + φ) + α₃ := by
  have hne : i ≠ i + 1 := fin_pow_two_ne_add_one hn i
  simp [periodicBandedMat, cosDiagMat_apply, leftShiftMat_apply, rightShiftMat_apply, hne]

/-- Off-diagonal and zero-sparsity entries of `periodicBandedMat` (`eq:matM`) for $n \ge 2$
($N = 2^n \ge 4$). -/
theorem periodicBandedMat_offDiag_apply (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) (hn : 2 ≤ n)
    {i j : Fin (2 ^ n)} (hij : i ≠ j) :
    periodicBandedMat n ω φ α₀ α₁ α₂ α₃ i j =
      if i = j + 1 then α₁ else if j = i + 1 then α₂ else 0 := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1lt : 1 < 2 ^ n := by omega
  have hdisj : ¬(i = j + 1 ∧ j = i + 1) := by
    rintro ⟨h1, h2⟩
    have hv1 := congr_arg Fin.val h1
    have hv2 := congr_arg Fin.val h2
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt] at hv1 hv2
    have hi := i.isLt
    have hj := j.isLt
    by_cases hw1 : j.val + 1 = 2 ^ n <;> by_cases hw2 : i.val + 1 = 2 ^ n
    · rw [hw1, Nat.mod_self] at hv1; rw [hw2, Nat.mod_self] at hv2; omega
    · rw [hw1, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [hw2, Nat.mod_self] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
  simp only [periodicBandedMat, Matrix.add_apply, Matrix.smul_apply, cosDiagMat_apply,
    leftShiftMat_apply, rightShiftMat_apply, Matrix.one_apply, hij, ↓reduceIte, smul_eq_mul,
    mul_zero, zero_add, add_zero]
  by_cases h1 : i = j + 1
  · have h2 : j ≠ j + 1 + 1 := by
      have : j ≠ i + 1 := fun h ↦ hdisj ⟨h1, h⟩
      rwa [h1] at this
    simp [h1, h2]
  · simp [h1]

/-- The four LCU unitaries for `periodicBandedMat` on `1 + n` qubits (`fig:lc_circuit`):
- `|00⟩`: $U_{C(\omega, \phi)}$
- `|01⟩`: $I \otimes L$
- `|10⟩`: $I \otimes R$
- `|11⟩`: $I \otimes I$ -/
noncomputable def periodicBandedBranches (n : ℕ) (ω φ : ℝ) :
    Fin (2 ^ 2) → Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ
  | ⟨0, _⟩ => cosBlockEncodingCircuit n ω φ
  | ⟨1, _⟩ => qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n)
  | ⟨2, _⟩ => qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n)
  | ⟨3, _⟩ => 1

theorem periodicBandedBranches_mem_unitaryGroup (n : ℕ) (ω φ : ℝ) (k : Fin (2 ^ 2)) :
    periodicBandedBranches n ω φ k ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · exact cosBlockEncodingCircuit_mem_unitaryGroup n ω φ
  · exact qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (leftShiftMatC_mem_unitaryGroup n)
  · exact qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (rightShiftMatC_mem_unitaryGroup n)
  · exact Submonoid.one_mem _
  · omega

/-- Full 3-ancilla LCU circuit $U_{M(\omega, \phi)}$ on $(2 + 1) + n$ qubits (`fig:lc_circuit`). -/
noncomputable def periodicBandedCircuit (n : ℕ) (ω φ : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    Matrix (Fin (2 ^ ((2 + 1) + n))) (Fin (2 ^ ((2 + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator 2 (1 + n) PREP (periodicBandedBranches n ω φ))

private theorem fin_four_sum {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 2) → M) :
    (∑ k : Fin (2 ^ 2), f k) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  let e4 : Fin 4 ≃ Fin (2 ^ 2) := finCongr (by decide)
  rw [← Fintype.sum_equiv e4 (fun i ↦ f (e4 i)) f (fun _ ↦ rfl), Fin.sum_univ_four]
  simp [e4, add_assoc]

private theorem periodicBandedBranches_isBlockEncoding (n : ℕ) (ω φ : ℝ) (k : Fin (2 ^ 2)) :
    IsBlockEncoding 1 n 1
      (match k with
        | ⟨0, _⟩ => cosDiagMatC n ω φ
        | ⟨1, _⟩ => leftShiftMatC n
        | ⟨2, _⟩ => rightShiftMatC n
        | ⟨3, _⟩ => 1)
      (periodicBandedBranches n ω φ k) := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · exact cosBlockEncodingCircuit_isBlockEncoding_phase n ω φ
  · rw [isBlockEncoding_iff]
    refine ⟨zero_lt_one, periodicBandedBranches_mem_unitaryGroup n ω φ ⟨1, hk⟩, ?_⟩
    ext i j
    simp only [periodicBandedBranches, topLeftBlock_apply]
    rw [qubitKron_apply_symm]
    simp
  · rw [isBlockEncoding_iff]
    refine ⟨zero_lt_one, periodicBandedBranches_mem_unitaryGroup n ω φ ⟨2, hk⟩, ?_⟩
    ext i j
    simp only [periodicBandedBranches, topLeftBlock_apply]
    rw [qubitKron_apply_symm]
    simp
  · rw [isBlockEncoding_iff]
    refine ⟨zero_lt_one, Submonoid.one_mem _, ?_⟩
    ext i j
    simp [periodicBandedBranches, topLeftBlock_apply, Matrix.one_apply]
  · omega

/-- **Main Banded Block-Encoding Theorem** (`fig:lc_circuit`, `eq:M_dec_I`):
Given non-negative coefficients $\alpha_0, \alpha_1, \alpha_2, \alpha_3 \ge 0$ with
$\alpha = \alpha_0 + \alpha_1 + \alpha_2 + \alpha_3 > 0$ and a 2-qubit state-preparation unitary
`PREP` preparing $(\sqrt{\alpha_j / \alpha})_{j=0}^3$, the 3-ancilla circuit
`periodicBandedCircuit n ω φ PREP` is an exact $(\alpha, 3)$-block encoding of
$M = \alpha_0 C(\omega, \phi) + \alpha_1 L + \alpha_2 R + \alpha_3 I$. -/
theorem periodicBandedCircuit_isBlockEncoding (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP : IsLcuPrep 2 ![α₀, α₁, α₂, α₃] (α₀ + α₁ + α₂ + α₃) PREP) :
    IsBlockEncoding (2 + 1) n (α₀ + α₁ + α₂ + α₃)
      (periodicBandedMatC n ω φ α₀ α₁ α₂ α₃)
      (periodicBandedCircuit n ω φ PREP) := by
  have hlcu := isBlockEncoding_lcuBlockEncodings 2 1 n hPREP
    (periodicBandedBranches_isBlockEncoding n ω φ)
  have hsum :
      (∑ k : Fin (2 ^ 2), ((![α₀, α₁, α₂, α₃] k : ℝ) : ℂ) •
        (match k with
          | ⟨0, _⟩ => cosDiagMatC n ω φ
          | ⟨1, _⟩ => leftShiftMatC n
          | ⟨2, _⟩ => rightShiftMatC n
          | ⟨3, _⟩ => 1)) =
        periodicBandedMatC n ω φ α₀ α₁ α₂ α₃ := by
    rw [fin_four_sum, periodicBandedMatC_eq_lcu]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  rwa [hsum] at hlcu

/-- Constructive existence of a 2-qubit unitary `PREP` realizing the 3-ancilla block encoding
`periodicBandedCircuit` for any nonnegative weights summing to a positive total
(`sec:be_sparse`, `eq:M_dec_I`). -/
theorem exists_periodicBandedCircuit_isBlockEncoding (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ)
    (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (h₃ : 0 ≤ α₃)
    (hpos : 0 < α₀ + α₁ + α₂ + α₃) :
    ∃ PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
      IsLcuPrep 2 ![α₀, α₁, α₂, α₃] (α₀ + α₁ + α₂ + α₃) PREP ∧
        IsBlockEncoding (2 + 1) n (α₀ + α₁ + α₂ + α₃)
          (periodicBandedMatC n ω φ α₀ α₁ α₂ α₃)
          (periodicBandedCircuit n ω φ PREP) := by
  have hw : ∀ j : Fin (2 ^ 2), 0 ≤ (![α₀, α₁, α₂, α₃] : Fin (2 ^ 2) → ℝ) j := by
    intro j
    fin_cases j <;> assumption
  have hsum : (∑ j : Fin (2 ^ 2), (![α₀, α₁, α₂, α₃] : Fin (2 ^ 2) → ℝ) j) =
      α₀ + α₁ + α₂ + α₃ := by
    rw [fin_four_sum]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary 2 hpos hw hsum
  exact ⟨PREP, hPREP, periodicBandedCircuit_isBlockEncoding n ω φ α₀ α₁ α₂ α₃ PREP hPREP⟩

/-- Signed LCU branches absorbing `(if αⱼ < 0 then (-1 : ℂ) else 1)` into each unitary branch so
arbitrary real weights `α₀ α₁ α₂ α₃` are handled directly (`sec:be_sparse`, `eq:M_dec_I`). -/
noncomputable def signedPeriodicBandedBranches (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) :
    Fin (2 ^ 2) → Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ
  | ⟨0, _⟩ => (if α₀ < 0 then (-1 : ℂ) else 1) • periodicBandedBranches n ω φ ⟨0, by decide⟩
  | ⟨1, _⟩ => (if α₁ < 0 then (-1 : ℂ) else 1) • periodicBandedBranches n ω φ ⟨1, by decide⟩
  | ⟨2, _⟩ => (if α₂ < 0 then (-1 : ℂ) else 1) • periodicBandedBranches n ω φ ⟨2, by decide⟩
  | ⟨3, _⟩ => (if α₃ < 0 then (-1 : ℂ) else 1) • periodicBandedBranches n ω φ ⟨3, by decide⟩

private theorem signed_smul_mem_unitaryGroup {m : ℕ} (r : ℝ)
    {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ) :
    (if r < 0 then (-1 : ℂ) else 1) • U ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := by
  split_ifs
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hUu := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.star_eq_conjTranspose] at hUu
    simp [hUu]
  · simpa using hU

theorem signedPeriodicBandedBranches_mem_unitaryGroup (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ)
    (k : Fin (2 ^ 2)) :
    signedPeriodicBandedBranches n ω φ α₀ α₁ α₂ α₃ k ∈
      Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · exact signed_smul_mem_unitaryGroup _ (periodicBandedBranches_mem_unitaryGroup n ω φ ⟨0,
    by decide⟩)
  · exact signed_smul_mem_unitaryGroup _ (periodicBandedBranches_mem_unitaryGroup n ω φ ⟨1,
    by decide⟩)
  · exact signed_smul_mem_unitaryGroup _ (periodicBandedBranches_mem_unitaryGroup n ω φ ⟨2,
    by decide⟩)
  · exact signed_smul_mem_unitaryGroup _ (periodicBandedBranches_mem_unitaryGroup n ω φ ⟨3,
    by decide⟩)
  · omega

/-- Signed 3-ancilla LCU circuit for `periodicBandedMat` with arbitrary real coefficients
`α₀ α₁ α₂ α₃ : ℝ` (`sec:be_sparse`, `eq:M_dec_I`). -/
noncomputable def signedPeriodicBandedCircuit (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    Matrix (Fin (2 ^ ((2 + 1) + n))) (Fin (2 ^ ((2 + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator 2 (1 + n) PREP (signedPeriodicBandedBranches n ω φ α₀ α₁ α₂ α₃))

private theorem isBlockEncoding_signed_smul {n : ℕ} (r : ℝ)
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {U : Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ}
    (h : IsBlockEncoding 1 n 1 A U) :
    IsBlockEncoding 1 n 1 ((if r < 0 then (-1 : ℂ) else 1) • A)
      ((if r < 0 then (-1 : ℂ) else 1) • U) := by
  rw [isBlockEncoding_iff] at h ⊢
  rcases h with ⟨hpos, hU, htop⟩
  refine ⟨hpos, signed_smul_mem_unitaryGroup r hU, ?_⟩
  rw [topLeftBlock_smul, htop]
  simp

private theorem abs_mul_sign_ofReal (r : ℝ) :
    ((|r| : ℝ) : ℂ) * (if r < 0 then (-1 : ℂ) else 1) = (r : ℂ) := by
  split_ifs with hr
  · rw [abs_of_neg hr, Complex.ofReal_neg]; ring
  · rw [abs_of_nonneg (not_lt.mp hr), mul_one]

/-- Exact `(|α₀| + |α₁| + |α₂| + |α₃|, 3)`-block encoding of `periodicBandedMatC` for arbitrary
real coefficients `α₀ α₁ α₂ α₃ : ℝ` (`sec:be_sparse`, `eq:M_dec_I`). -/
theorem signedPeriodicBandedCircuit_isBlockEncoding (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP : IsLcuPrep 2 ![|α₀|, |α₁|, |α₂|, |α₃|] (|α₀| + |α₁| + |α₂| + |α₃|) PREP) :
    IsBlockEncoding (2 + 1) n (|α₀| + |α₁| + |α₂| + |α₃|)
      (periodicBandedMatC n ω φ α₀ α₁ α₂ α₃)
      (signedPeriodicBandedCircuit n ω φ α₀ α₁ α₂ α₃ PREP) := by
  let A : Fin (2 ^ 2) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
    | ⟨0, _⟩ => (if α₀ < 0 then (-1 : ℂ) else 1) • cosDiagMatC n ω φ
    | ⟨1, _⟩ => (if α₁ < 0 then (-1 : ℂ) else 1) • leftShiftMatC n
    | ⟨2, _⟩ => (if α₂ < 0 then (-1 : ℂ) else 1) • rightShiftMatC n
    | ⟨3, _⟩ => (if α₃ < 0 then (-1 : ℂ) else 1) • 1
  have hW : ∀ k : Fin (2 ^ 2),
      IsBlockEncoding 1 n 1 (A k) (signedPeriodicBandedBranches n ω φ α₀ α₁ α₂ α₃ k) := by
    intro k
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · exact isBlockEncoding_signed_smul α₀
        (periodicBandedBranches_isBlockEncoding n ω φ ⟨0, by decide⟩)
    · exact isBlockEncoding_signed_smul α₁
        (periodicBandedBranches_isBlockEncoding n ω φ ⟨1, by decide⟩)
    · exact isBlockEncoding_signed_smul α₂
        (periodicBandedBranches_isBlockEncoding n ω φ ⟨2, by decide⟩)
    · exact isBlockEncoding_signed_smul α₃
        (periodicBandedBranches_isBlockEncoding n ω φ ⟨3, by decide⟩)
    · omega
  have hlcu := isBlockEncoding_lcuBlockEncodings 2 1 n hPREP hW
  have hsum :
      (∑ k : Fin (2 ^ 2), ((![|α₀|, |α₁|, |α₂|, |α₃|] k : ℝ) : ℂ) • A k) =
        periodicBandedMatC n ω φ α₀ α₁ α₂ α₃ := by
    rw [fin_four_sum, periodicBandedMatC_eq_lcu]
    have hw0 : (![|α₀|, |α₁|, |α₂|, |α₃|] : Fin (2 ^ 2) → ℝ) ⟨0, by decide⟩ = |α₀| := rfl
    have hw1 : (![|α₀|, |α₁|, |α₂|, |α₃|] : Fin (2 ^ 2) → ℝ) ⟨1, by decide⟩ = |α₁| := rfl
    have hw2 : (![|α₀|, |α₁|, |α₂|, |α₃|] : Fin (2 ^ 2) → ℝ) ⟨2, by decide⟩ = |α₂| := rfl
    have hw3 : (![|α₀|, |α₁|, |α₂|, |α₃|] : Fin (2 ^ 2) → ℝ) ⟨3, by decide⟩ = |α₃| := rfl
    have hA0 : A ⟨0, by decide⟩ = (if α₀ < 0 then (-1 : ℂ) else 1) • cosDiagMatC n ω φ := rfl
    have hA1 : A ⟨1, by decide⟩ = (if α₁ < 0 then (-1 : ℂ) else 1) • leftShiftMatC n := rfl
    have hA2 : A ⟨2, by decide⟩ = (if α₂ < 0 then (-1 : ℂ) else 1) • rightShiftMatC n := rfl
    have hA3 : A ⟨3, by decide⟩ = (if α₃ < 0 then (-1 : ℂ) else 1) • 1 := rfl
    rw [hw0, hw1, hw2, hw3, hA0, hA1, hA2, hA3]
    simp only [smul_smul, abs_mul_sign_ofReal]
  rwa [hsum] at hlcu

/-- Constructive existence of a 2-qubit unitary `PREP` for the signed 3-ancilla LCU block encoding
with arbitrary nonzero real weights `α₀ α₁ α₂ α₃ : ℝ` (`sec:be_sparse`, `eq:M_dec_I`). -/
theorem exists_signedPeriodicBandedCircuit_isBlockEncoding (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ)
    (hpos : 0 < |α₀| + |α₁| + |α₂| + |α₃|) :
    ∃ PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
      IsLcuPrep 2 ![|α₀|, |α₁|, |α₂|, |α₃|] (|α₀| + |α₁| + |α₂| + |α₃|) PREP ∧
        IsBlockEncoding (2 + 1) n (|α₀| + |α₁| + |α₂| + |α₃|)
          (periodicBandedMatC n ω φ α₀ α₁ α₂ α₃)
          (signedPeriodicBandedCircuit n ω φ α₀ α₁ α₂ α₃ PREP) := by
  have hw : ∀ j : Fin (2 ^ 2), 0 ≤ (![|α₀|, |α₁|, |α₂|, |α₃|] : Fin (2 ^ 2) → ℝ) j := by
    intro j
    fin_cases j <;> exact abs_nonneg _
  have hsum : (∑ j : Fin (2 ^ 2), (![|α₀|, |α₁|, |α₂|, |α₃|] : Fin (2 ^ 2) → ℝ) j) =
      |α₀| + |α₁| + |α₂| + |α₃| := by
    rw [fin_four_sum]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary 2 hpos hw hsum
  exact ⟨PREP, hPREP, signedPeriodicBandedCircuit_isBlockEncoding n ω φ α₀ α₁ α₂ α₃ PREP hPREP⟩

/-- Corner-zeroed tridiagonal periodic-diagonal matrix (`main.tex` line 347), obtained from
`periodicBandedMat` by zeroing the periodic wrap-around entries `(0, 2^n - 1)` and
`(2^n - 1, 0)`. -/
noncomputable def tridiagonalPeriodicBandedMat (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  let last : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = last) ∨ (i = last ∧ j = 0) then 0
    else periodicBandedMat n ω φ α₀ α₁ α₂ α₃ i j

@[simp, grind =]
theorem tridiagonalPeriodicBandedMat_apply (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) (i j : Fin (2 ^ n)) :
    tridiagonalPeriodicBandedMat n ω φ α₀ α₁ α₂ α₃ i j =
      if (i = 0 ∧ j = ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩) ∨
          (i = ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ ∧ j = 0) then 0
      else periodicBandedMat n ω φ α₀ α₁ α₂ α₃ i j := rfl

/-- For $n \ge 2$ ($2^n \ge 4$), zeroing $(0, 2^n - 1)$ and $(2^n - 1, 0)$ subtracts
$\alpha_1 E_{0, 2^n - 1} + \alpha_2 E_{2^n - 1, 0}$ from `periodicBandedMat` (`main.tex` line 347).
-/
theorem tridiagonalPeriodicBandedMat_eq_sub (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ) (hn : 2 ≤ n) :
    tridiagonalPeriodicBandedMat n ω φ α₀ α₁ α₂ α₃ =
      periodicBandedMat n ω φ α₀ α₁ α₂ α₃ -
        α₁ • Matrix.single 0 ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ 1 -
        α₂ • Matrix.single ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ 0 1 := by
  let last : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h0last : (0 : Fin (2 ^ n)) ≠ last := by
    intro h; have hv := congr_arg Fin.val h; dsimp [last] at hv; omega
  have h1lt : 1 < 2 ^ n := by omega
  have hwrap0 : (0 : Fin (2 ^ n)) = last + 1 := by
    apply Fin.ext
    simp only [Fin.val_zero, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt, last]
    rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega, Nat.mod_self]
  have hne0 : last ≠ (0 : Fin (2 ^ n)) + 1 := by
    intro h; have hv := congr_arg Fin.val h
    simp only [zero_add, Fin.val_one', Nat.mod_eq_of_lt h1lt, last] at hv
    omega
  have hM0 : periodicBandedMat n ω φ α₀ α₁ α₂ α₃ 0 last = α₁ := by
    rw [periodicBandedMat_offDiag_apply n ω φ α₀ α₁ α₂ α₃ hn h0last]
    simp [hwrap0]
  have hM1 : periodicBandedMat n ω φ α₀ α₁ α₂ α₃ last 0 = α₂ := by
    rw [periodicBandedMat_offDiag_apply n ω φ α₀ α₁ α₂ α₃ hn h0last.symm]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
      ite_eq_left_iff.mpr fun h ↦ absurd hwrap0 h]
  ext i j
  simp only [tridiagonalPeriodicBandedMat_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  by_cases h0 : i = 0 ∧ j = last
  · obtain ⟨rfl, rfl⟩ := h0
    dsimp only [last] at h0last hM0 ⊢
    simp [h0last, hM0]
  · by_cases h1 : i = last ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h1
      dsimp only [last] at h0last hM1 ⊢
      simp [h0last, hM1]
    · have h0' : ¬(0 = i ∧ last = j) := fun ⟨hi, hj⟩ ↦ h0 ⟨hi.symm, hj.symm⟩
      have h1' : ¬(last = i ∧ 0 = j) := fun ⟨hi, hj⟩ ↦ h1 ⟨hi.symm, hj.symm⟩
      dsimp only [last] at h0 h1 h0' h1'
      simp [h0, h1, h0', h1']

/-- All strictly off-tridiagonal entries ($|i - j| > 1$) of `tridiagonalPeriodicBandedMat` vanish
(`main.tex` line 347). -/
theorem tridiagonalPeriodicBandedMat_offTridiag_apply (n : ℕ) (ω φ α₀ α₁ α₂ α₃ : ℝ)
    {i j : Fin (2 ^ n)} (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    tridiagonalPeriodicBandedMat n ω φ α₀ α₁ α₂ α₃ i j = 0 := by
  let last : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩
  have hn : 2 ≤ n := by
    by_contra hlt
    have hle : n ≤ 1 := by omega
    have h2 : 2 ^ n ≤ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl <;> norm_num
    have hi := i.isLt
    have hj := j.isLt
    omega
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1lt : 1 < 2 ^ n := by omega
  have hne : i ≠ j := by intro h; subst h; omega
  rw [tridiagonalPeriodicBandedMat_apply]
  split_ifs with hcorner
  · rfl
  · rw [periodicBandedMat_offDiag_apply n ω φ α₀ α₁ α₂ α₃ hn hne]
    have hnot1 : i ≠ j + 1 := by
      intro heq
      have hv := congr_arg Fin.val heq
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt] at hv
      have hj := j.isLt
      by_cases hwrap : j.val + 1 = 2 ^ n
      · rw [hwrap, Nat.mod_self] at hv
        exact hcorner (Or.inl ⟨Fin.ext hv, Fin.ext (by dsimp [last]; omega)⟩)
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
    have hnot2 : j ≠ i + 1 := by
      intro heq
      have hv := congr_arg Fin.val heq
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt] at hv
      have hi := i.isLt
      by_cases hwrap : i.val + 1 = 2 ^ n
      · rw [hwrap, Nat.mod_self] at hv
        exact hcorner (Or.inr ⟨Fin.ext (by dsimp [last]; omega), Fin.ext hv⟩)
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
    simp [hnot1, hnot2]

/-! ### 2. Concrete two-qubit example `n = 2, ω = π / 2, PREP = H ⊗ H` (`eq:Mexample`) -/

/-- Two-qubit Hadamard state-preparation unitary $\mathrm{PREP} = H \otimes H$
(`main.tex` line 349). -/
noncomputable def twoQubitHadamardPrep : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  qubitKron (lift1Qubit hadamardMat) (lift1Qubit hadamardMat)

theorem twoQubitHadamardPrep_isLcuPrep :
    IsLcuPrep 2 ![1 / 4, 1 / 4, 1 / 4, 1 / 4] 1 twoQubitHadamardPrep := by
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · rw [fin_four_sum]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact qubitKron_mem_unitaryGroup
      (lift1Qubit_mem_unitaryGroup hadamardMat_mem_unitaryGroup)
      (lift1Qubit_mem_unitaryGroup hadamardMat_mem_unitaryGroup)
  · intro j
    have hsqrt : Real.sqrt ((1 / 4 : ℝ) / 1) = 1 / 2 := by
      rw [div_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hhad : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩
    · have hv : (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ⟨0, hj⟩ = 1 / 4 := rfl
      change twoQubitHadamardPrep ((qubitSplitEquiv 1 1).symm (0, 0))
          ((qubitSplitEquiv 1 1).symm (0, 0)) = _
      rw [hv, hsqrt, twoQubitHadamardPrep, qubitKron_apply_symm, lift1Qubit_apply_zero_zero,
        hadamardMat_def, QuantumInformation.hadamardMat_apply]
      simpa using hhad
    · have hv : (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ⟨1, hj⟩ = 1 / 4 := rfl
      change twoQubitHadamardPrep ((qubitSplitEquiv 1 1).symm (0, 1))
          ((qubitSplitEquiv 1 1).symm (0, 0)) = _
      rw [hv, hsqrt, twoQubitHadamardPrep, qubitKron_apply_symm, lift1Qubit_apply_zero_zero,
        lift1Qubit_apply_one_zero, hadamardMat_def, QuantumInformation.hadamardMat_apply,
        QuantumInformation.hadamardMat_apply]
      simpa using hhad
    · have hv : (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ⟨2, hj⟩ = 1 / 4 := rfl
      change twoQubitHadamardPrep ((qubitSplitEquiv 1 1).symm (1, 0))
          ((qubitSplitEquiv 1 1).symm (0, 0)) = _
      rw [hv, hsqrt, twoQubitHadamardPrep, qubitKron_apply_symm, lift1Qubit_apply_one_zero,
        lift1Qubit_apply_zero_zero, hadamardMat_def, QuantumInformation.hadamardMat_apply,
        QuantumInformation.hadamardMat_apply]
      simpa using hhad
    · have hv : (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ⟨3, hj⟩ = 1 / 4 := rfl
      change twoQubitHadamardPrep ((qubitSplitEquiv 1 1).symm (1, 1))
          ((qubitSplitEquiv 1 1).symm (0, 0)) = _
      rw [hv, hsqrt, twoQubitHadamardPrep, qubitKron_apply_symm, lift1Qubit_apply_one_zero,
        hadamardMat_def, QuantumInformation.hadamardMat_apply]
      simpa using hhad
    · omega

/-- Concrete $4 \times 4$ periodic banded matrix for $n = 2, \omega = \pi/2, \alpha_j = 1/4$
(`eq:Mexample`). -/
noncomputable def exampleTwoQubitMat : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ :=
  periodicBandedMat 2 (Real.pi / 2) 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4)

/-- Full explicit $4 \times 4$ matrix evaluation of `exampleTwoQubitMat` (`eq:Mexample`,
`main.tex` line 352). -/
theorem exampleTwoQubitMat_eq_explicit :
    exampleTwoQubitMat = (1 / 4 : ℝ) • !![2, 1, 0, 1; 1, 1, 1, 0; 0, 1, 0, 1; 1, 0, 1, 1] := by
  have hcos2 : Real.cos ((2 : ℝ) * (Real.pi / 2)) = -1 := by
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have hcos3 : Real.cos ((3 : ℝ) * (Real.pi / 2)) = 0 := by
    rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleTwoQubitMat, periodicBandedMat, cosDiagMat_apply, leftShiftMat_apply,
      rightShiftMat_apply, hcos2, hcos3]; norm_num

/-- Entry-by-entry evaluation of `exampleTwoQubitMat` matching `eq:Mexample`
(`main.tex` line 354). -/
theorem exampleTwoQubitMat_entries :
    exampleTwoQubitMat 0 0 = 1 / 2 ∧
    exampleTwoQubitMat 1 1 = 1 / 4 ∧
    exampleTwoQubitMat 2 2 = 0 ∧
    exampleTwoQubitMat 3 3 = 1 / 4 ∧
    exampleTwoQubitMat 0 1 = 1 / 4 ∧
    exampleTwoQubitMat 0 3 = 1 / 4 ∧
    exampleTwoQubitMat 0 2 = 0 := by
  rw [exampleTwoQubitMat_eq_explicit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- `periodicBandedCircuit 2 (Real.pi / 2) 0 twoQubitHadamardPrep` is an exact $(1, 3)$-block
encoding of `exampleTwoQubitMat` (`eq:Mexample`). -/
theorem exampleTwoQubitCircuit_isBlockEncoding :
    IsBlockEncoding (2 + 1) 2 1
      (exampleTwoQubitMat.map Complex.ofReal)
      (periodicBandedCircuit 2 (Real.pi / 2) 0 twoQubitHadamardPrep) := by
  have hsum : (1 / 4 : ℝ) + 1 / 4 + 1 / 4 + 1 / 4 = 1 := by norm_num
  have hprep : IsLcuPrep 2 ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
      ((1 / 4 : ℝ) + 1 / 4 + 1 / 4 + 1 / 4) twoQubitHadamardPrep := by
    rw [hsum]
    exact twoQubitHadamardPrep_isLcuPrep
  have h := periodicBandedCircuit_isBlockEncoding 2 (Real.pi / 2) 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4)
    twoQubitHadamardPrep hprep
  rwa [hsum] at h

end Papers.arxiv_2602_10589
