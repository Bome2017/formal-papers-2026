module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.PhaseTransition

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Qubit Block-Depolarizing Channel and Binary-Pair Entropy (Section 4)

Formalization of Section 4 (`\label{sec:exp}`, Section 4.1, `main.tex:628-655`) and Appendix F
(`main.tex:1212-1256`) of
`arXiv:2601.19126v2`: the two-qubit block-depolarizing channel $\mathcal{N}_\beta$, its
Heisenberg-induced observable spectrum, and the binary-pair entropy parametrization $s(\tau)$ and
KKT extremal-energy bounds used in Propositions 1–2.

## Main declarations

- `blockDepolarizingChannel`, `blockDepolarizingChannel_apply`: CPTP two-qubit block-depolarizing
  channel $\mathcal{N}_\beta$ for $\beta \in [0, 1]$.
- `inducedObsA_blockDepolarizingChannel`, `sortedEigvals_inducedObsA_blockDepolarizingChannel`,
  `sortedEigvals_inducedObsB_blockDepolarizingChannel`: diagonal form and sorted eigenvalues
  $(a, a, b, b)$ of $\mathcal{N}_\beta^\dagger(|\phi\rangle\langle\phi|)$.
- `binaryPairEntropy`, `exists_unique_binaryPairEntropy`, `exists_unique_binaryPairEntropy_Icc`,
  `binaryPairEntropy_inv_strictAnti`: binary-pair entropy
  $s(\tau) = \log 2 - \tau\log\tau - (1-\tau)\log(1-\tau)$, unique inversion on $(1/2, 1)$ and
  $[1/2, 1)$, and strict anti-monotonicity.
- `jMax_le_of_pair_weights`, `jMax_le_of_pair_weights_Icc`, `jMin_ge_of_pair_weights`,
  `jMin_ge_of_pair_weights_Icc`: KKT upper and lower bounds on $J_{\max}$ and $J_{\min}$ at
  entropy level $s(\tau)$.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 4 & Section 4.1 (`\label{sec:exp}`,
  `main.tex:628-655`): `evenIdx4`, `oddIdx4`, `evenProj4`, `oddProj4`, `blockDepolKraus`,
  `blockDepolarizingChannel`, `blockDepolarizingChannel_apply`,
  `inducedObsA_blockDepolarizingChannel`, `sortedEigvals_inducedObsA_blockDepolarizingChannel`,
  `sortedEigvals_inducedObsB_blockDepolarizingChannel`.
- Appendix F (`main.tex:1212-1256`): `binaryPairEntropy`, `exists_unique_binaryPairEntropy`,
  `exists_unique_binaryPairEntropy_Icc`, `binaryPairEntropy_inv_strictAnti`,
  `jMax_le_of_pair_weights`, `jMax_le_of_pair_weights_Icc`, `jMin_ge_of_pair_weights`,
  `jMin_ge_of_pair_weights_Icc`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2601_19126

/-! ### Two-Qubit Block-Depolarizing Channel (`\label{eq:Ebeta}`, Section 4.1) -/

section BlockDepolarizingChannel

/-- Computational basis indices `{0, 3}` corresponding to the even-parity two-qubit subspace
`span{|00⟩, |11⟩}` of `ℂ⁴ ≅ (ℂ²)⊗²`. -/
@[expose] def evenIdx4 : Fin 2 → Fin 4 := ![0, 3]

/-- Computational basis indices `{1, 2}` corresponding to the odd-parity two-qubit subspace
`span{|01⟩, |10⟩}` of `ℂ⁴ ≅ (ℂ²)⊗²`. -/
@[expose] def oddIdx4 : Fin 2 → Fin 4 := ![1, 2]

/-- Orthogonal projector `P₀ = |00⟩⟨00| + |11⟩⟨11|` onto the even two-qubit subspace. -/
@[expose] def evenProj4 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 0, 0, 1]

/-- Orthogonal projector `P₁ = I₄ - P₀ = |01⟩⟨01| + |10⟩⟨10|` onto the odd two-qubit subspace. -/
@[expose] def oddProj4 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![0, 1, 1, 0]

theorem evenProj4_add_oddProj4 : evenProj4 + oddProj4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evenProj4, oddProj4]

private lemma ofMatrix_symm_smul {n : Type*} (c : ℂ) (A : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (c • A) = c • CStarMatrix.ofMatrix.symm A :=
  rfl

private lemma ofMatrix_symm_mul {n : Type*} [Fintype n] (A B : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (A * B) = CStarMatrix.ofMatrix.symm A * CStarMatrix.ofMatrix.symm B :=
  rfl

private lemma ofMatrix_symm_conjTranspose {n : Type*} (A : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm A.conjTranspose = (CStarMatrix.ofMatrix.symm A)ᴴ :=
  rfl

private lemma ofMatrix_symm_sum {ι n : Type*} (s : Finset ι)
    (f : ι → CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (∑ k ∈ s, f k) = ∑ k ∈ s, CStarMatrix.ofMatrix.symm (f k) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    rfl

/-- Kraus operators on `(Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ⊕ (Fin 4 × Fin 4)` realizing the
two-qubit block-depolarizing channel `𝒩_β` for `β ∈ [0, 1]` (Equation `\eqref{eq:Ebeta}`,
Section 4.1, `main.tex:633-641`). -/
@[expose] def blockDepolKraus (β : ℝ) :
    (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ⊕ (Fin 4 × Fin 4) → CStarMatrix (Fin 4) (Fin 4) ℂ
  | Sum.inl (a, b) =>
      ((Real.sqrt ((1 - β) / 2) : ℂ) •
        CStarMatrix.ofMatrix (Matrix.single (evenIdx4 a) (evenIdx4 b) 1))
  | Sum.inr (Sum.inl (a, b)) =>
      ((Real.sqrt ((1 - β) / 2) : ℂ) •
        CStarMatrix.ofMatrix (Matrix.single (oddIdx4 a) (oddIdx4 b) 1))
  | Sum.inr (Sum.inr (r, s)) =>
      ((Real.sqrt (β / 4) : ℂ) •
        CStarMatrix.ofMatrix (Matrix.single r s 1))

theorem blockDepolKraus_sum_sq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∑ k, (blockDepolKraus β k).conjTranspose * blockDepolKraus β k = 1 := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [ofMatrix_symm_sum]
  ext i j
  have hsingle (u v : Fin 4) :
      ((Matrix.single u v (1 : ℂ))ᴴ * Matrix.single u v (1 : ℂ)) i j =
        if i = v ∧ j = v then 1 else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single u]
    · by_cases hiv : v = i <;> by_cases hjv : v = j <;> simp_all [eq_comm]
    · intro r _ hr
      simp [hr.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, blockDepolKraus,
    ofMatrix_symm_mul, ofMatrix_symm_conjTranspose, ofMatrix_symm_smul,
    CStarMatrix.ofMatrix.symm_apply_apply, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Complex.star_def, Complex.conj_ofReal, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, hsingle, ← mul_assoc,
    Fin.sum_univ_two, Fin.sum_univ_four, evenIdx4, oddIdx4]
  have hsq1 : (Real.sqrt ((1 - β) / 2) : ℂ) * (Real.sqrt ((1 - β) / 2) : ℂ) =
      (((1 - β) / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 - β) / 2)
  have hsq2 : (Real.sqrt (β / 4) : ℂ) * (Real.sqrt (β / 4) : ℂ) = ((β / 4 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ β / 4)
  rw [hsq1, hsq2]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Two-qubit block-depolarizing channel** `𝒩_β` (`\label{eq:Ebeta}`, Section 4.1,
`main.tex:633-641`) for `β ∈ [0, 1]`, constructed as a completely positive trace-preserving map via
`QuantumInformation.QuantumChannel.ofSchrodingerKraus`. -/
@[expose] def blockDepolarizingChannel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    QuantumInformation.QuantumChannel (Fin 4) (Fin 4) :=
  QuantumInformation.QuantumChannel.ofSchrodingerKraus
    (blockDepolKraus β) (blockDepolKraus_sum_sq hβ0 hβ1)

/-- Explicit action of `𝒩_β(ρ)` in terms of the even and odd subspace projectors `P₀, P₁`
(Equation `\eqref{eq:Ebeta}`, `main.tex:635-641`). -/
theorem blockDepolarizingChannel_apply {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (ρ : CStarMatrix (Fin 4) (Fin 4) ℂ) :
    CStarMatrix.ofMatrix.symm (blockDepolarizingChannel hβ0 hβ1 ρ) =
      (((1 - β) / 2 : ℝ) : ℂ) •
        ((evenProj4 * CStarMatrix.ofMatrix.symm ρ).trace • evenProj4 +
          (oddProj4 * CStarMatrix.ofMatrix.symm ρ).trace • oddProj4) +
      ((β / 4 : ℝ) : ℂ) • ((CStarMatrix.ofMatrix.symm ρ).trace • 1) := by
  rw [blockDepolarizingChannel, QuantumInformation.QuantumChannel.ofSchrodingerKraus_apply,
    ofMatrix_symm_sum]
  ext i j
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, blockDepolKraus,
    ofMatrix_symm_mul, ofMatrix_symm_conjTranspose, ofMatrix_symm_smul,
    CStarMatrix.ofMatrix.symm_apply_apply, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Complex.star_def, Complex.conj_ofReal, smul_smul, Matrix.sum_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    Fin.sum_univ_two, Fin.sum_univ_four, evenProj4, oddProj4,
    Matrix.diagonal_apply, Matrix.one_apply]
  have hsq1 : (Real.sqrt ((1 - β) / 2) : ℂ) * (Real.sqrt ((1 - β) / 2) : ℂ) =
      (((1 - β) / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 - β) / 2)
  have hsq2 : (Real.sqrt (β / 4) : ℂ) * (Real.sqrt (β / 4) : ℂ) = ((β / 4 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ β / 4)
  rw [hsq1, hsq2]
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Fin.sum_univ_four, evenIdx4, oddIdx4] <;>
    ring

/-- Explicit diagonal form of the Heisenberg-induced observable `K_φ = 𝒩_β†(|φ⟩⟨φ|)` for a
unit probe `φ ∈ ℂ⁴` with even-subspace weight `t = |φ₀|² + |φ₃|²` (Section 4.1,
`main.tex:643-648`). -/
theorem inducedObsA_blockDepolarizingChannel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {φ : Fin 4 → ℂ} (hφ : IsUnitVec φ) :
    let t : ℝ := Complex.normSq (φ 0) + Complex.normSq (φ 3)
    let v : ℝ := (1 - β) * (t / 2) + β / 4
    let w : ℝ := (1 - β) * ((1 - t) / 2) + β / 4
    CStarMatrix.ofMatrix.symm (inducedObsA (blockDepolarizingChannel hβ0 hβ1) φ) =
      Matrix.diagonal ![((v : ℝ) : ℂ), ((w : ℝ) : ℂ), ((w : ℝ) : ℂ), ((v : ℝ) : ℂ)] := by
  intro t v w
  have hsum_norm : Complex.normSq (φ 0) + Complex.normSq (φ 1) +
      Complex.normSq (φ 2) + Complex.normSq (φ 3) = 1 := by
    have h1 := (isUnitVec_iff φ).mp hφ
    simpa [Fin.sum_univ_four, add_assoc] using h1
  refine Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_
  let ρ : CStarMatrix (Fin 4) (Fin 4) ℂ := CStarMatrix.ofMatrix X
  have htr_L :
      (X * CStarMatrix.ofMatrix.symm (inducedObsA (blockDepolarizingChannel hβ0 hβ1) φ)).trace =
        CStarMatrix.trace (ρ * inducedObsA (blockDepolarizingChannel hβ0 hβ1) φ) := by
    rw [CStarMatrix.trace_def, ofMatrix_symm_mul, CStarMatrix.ofMatrix.symm_apply_apply]
  have happly :
      (blockDepolarizingChannel hβ0 hβ1).toCP ρ = blockDepolarizingChannel hβ0 hβ1 ρ := rfl
  have hpure : ∀ i j : Fin 4,
      CStarMatrix.ofMatrix.symm (CStarMatrix.pureState φ) i j = φ i * star (φ j) := fun _ _ ↦ rfl
  rw [htr_L, inducedObsA_def, CompletelyPositiveMap.trace_mul_dual, CStarMatrix.trace_def,
    ofMatrix_symm_mul, happly, blockDepolarizingChannel_apply hβ0 hβ1 ρ,
    CStarMatrix.ofMatrix.symm_apply_apply]
  suffices hgoal :
      (((1 - (β : ℂ)) / 2 * (X 0 0 + X 3 3) +
          (β : ℂ) / 4 * (X 0 0 + X 1 1 + X 2 2 + X 3 3)) *
        ((Complex.normSq (φ 0) : ℝ) : ℂ) +
        ((1 - (β : ℂ)) / 2 * (X 1 1 + X 2 2) +
          (β : ℂ) / 4 * (X 0 0 + X 1 1 + X 2 2 + X 3 3)) *
        ((Complex.normSq (φ 1) : ℝ) : ℂ) +
        ((1 - (β : ℂ)) / 2 * (X 1 1 + X 2 2) +
          (β : ℂ) / 4 * (X 0 0 + X 1 1 + X 2 2 + X 3 3)) *
        ((Complex.normSq (φ 2) : ℝ) : ℂ) +
        ((1 - (β : ℂ)) / 2 * (X 0 0 + X 3 3) +
          (β : ℂ) / 4 * (X 0 0 + X 1 1 + X 2 2 + X 3 3)) *
        ((Complex.normSq (φ 3) : ℝ) : ℂ)) =
      X 0 0 * (v : ℂ) + X 1 1 * (w : ℂ) + X 2 2 * (w : ℂ) + X 3 3 * (v : ℂ) by
    simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, evenProj4, oddProj4, hpure,
      Complex.mul_conj] using hgoal
  have htot_eq : ((Complex.normSq (φ 0) : ℝ) : ℂ) + ((Complex.normSq (φ 1) : ℝ) : ℂ) +
      ((Complex.normSq (φ 2) : ℝ) : ℂ) + ((Complex.normSq (φ 3) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hsum_norm
  dsimp only [v, w, t]
  push_cast
  linear_combination
    (((1 - (β : ℂ)) / 2) * (X 1 1 + X 2 2) +
      ((β : ℂ) / 4) * (X 0 0 + X 1 1 + X 2 2 + X 3 3)) * htot_eq

/-- Helper: sorted eigenvalues of `diag(v, w, w, v)` for real `v, w` are
`![max v w, max v w, min v w, min v w]` (`\label{eq:spec-depor}`, `main.tex:650-654`). -/
private lemma sortedEigvals_diag_vwwv (v w : ℝ)
    (hH : (Matrix.diagonal
      ![((v : ℝ) : ℂ), ((w : ℝ) : ℂ), ((w : ℝ) : ℂ), ((v : ℝ) : ℂ)]).IsHermitian) :
    sortedEigvals
      (Matrix.diagonal ![((v : ℝ) : ℂ), ((w : ℝ) : ℂ), ((w : ℝ) : ℂ), ((v : ℝ) : ℂ)]) hH =
      ![max v w, max v w, min v w, min v w] := by
  by_cases hvw : w ≤ v
  · let P : Matrix (Fin 4) (Fin 4) ℂ :=
      fun i j ↦ if j = (![0, 3, 1, 2] : Fin 4 → Fin 4) i then 1 else 0
    have hP : P ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      refine Matrix.mem_unitaryGroup_iff.mpr ?_
      ext i j
      rw [Matrix.star_eq_conjTranspose]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [P]
    let U : Matrix.unitaryGroup (Fin 4) ℂ := ⟨P, hP⟩
    have hconj :
        U.1 * Matrix.diagonal ![((v : ℝ) : ℂ), ((w : ℝ) : ℂ), ((w : ℝ) : ℂ), ((v : ℝ) : ℂ)] *
          U.1ᴴ =
          Matrix.diagonal fun j : Fin 4 ↦ ((![max v w, max v w, min v w, min v w] j : ℝ) : ℂ) := by
      ext i j
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [P, max_eq_left hvw, min_eq_right hvw]
    have hanti : Antitone (![max v w, max v w, min v w, min v w] : Fin 4 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [← sortedEigvals_mul_mul_conjTranspose hH U]
    have hdiag := sortedEigvals_diagonal_of_antitone hanti
    convert hdiag using 2
  · push Not at hvw
    let P : Matrix (Fin 4) (Fin 4) ℂ :=
      fun i j ↦ if j = (![1, 2, 0, 3] : Fin 4 → Fin 4) i then 1 else 0
    have hP : P ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      refine Matrix.mem_unitaryGroup_iff.mpr ?_
      ext i j
      rw [Matrix.star_eq_conjTranspose]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [P]
    let U : Matrix.unitaryGroup (Fin 4) ℂ := ⟨P, hP⟩
    have hconj :
        U.1 * Matrix.diagonal ![((v : ℝ) : ℂ), ((w : ℝ) : ℂ), ((w : ℝ) : ℂ), ((v : ℝ) : ℂ)] *
          U.1ᴴ =
          Matrix.diagonal fun j : Fin 4 ↦ ((![max v w, max v w, min v w, min v w] j : ℝ) : ℂ) := by
      ext i j
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [P, max_eq_right hvw.le, min_eq_left hvw.le]
    have hanti : Antitone (![max v w, max v w, min v w, min v w] : Fin 4 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [← sortedEigvals_mul_mul_conjTranspose hH U]
    have hdiag := sortedEigvals_diagonal_of_antitone hanti
    convert hdiag using 2

/-- **Spectrum of `𝒩_β†(|φ⟩⟨φ|)` (`\label{eq:spec-depor}`, Section 4.1, `main.tex:649-654`)**:
for `β ∈ [0, 1]` and any unit probe `φ ∈ ℂ⁴`, the sorted eigenvalues of `𝒩_β†(|φ⟩⟨φ|)` are
`![a, a, b, b]` with `a + b = 1 / 2` and `1 / 4 ≤ a ≤ (2 - β) / 4`. -/
theorem sortedEigvals_inducedObsA_blockDepolarizingChannel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {φ : Fin 4 → ℂ} (hφ : IsUnitVec φ) :
    ∃ a b : ℝ,
      0 ≤ b ∧ b ≤ a ∧ a + b = 1 / 2 ∧
      1 / 4 ≤ a ∧ a ≤ (2 - β) / 4 ∧
      ∀ hH : (CStarMatrix.ofMatrix.symm
        (inducedObsA (blockDepolarizingChannel hβ0 hβ1) φ)).IsHermitian,
        sortedEigvals (CStarMatrix.ofMatrix.symm
          (inducedObsA (blockDepolarizingChannel hβ0 hβ1) φ)) hH = ![a, a, b, b] := by
  let t : ℝ := Complex.normSq (φ 0) + Complex.normSq (φ 3)
  let v : ℝ := (1 - β) * (t / 2) + β / 4
  let w : ℝ := (1 - β) * ((1 - t) / 2) + β / 4
  have ht0 : 0 ≤ t := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have ht1 : t ≤ 1 := by
    have h1 := (isUnitVec_iff φ).mp hφ
    have h2 : Complex.normSq (φ 0) + Complex.normSq (φ 1) +
        Complex.normSq (φ 2) + Complex.normSq (φ 3) = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using h1
    have h1n := Complex.normSq_nonneg (φ 1)
    have h2n := Complex.normSq_nonneg (φ 2)
    dsimp only [t]
    linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; nlinarith
  have hw0 : 0 ≤ w := by dsimp only [w]; nlinarith
  have hvw_sum : v + w = 1 / 2 := by dsimp only [v, w]; ring
  refine ⟨max v w, min v w, le_min hv0 hw0, min_le_max, ?_, ?_, ?_, ?_⟩
  · rcases le_total v w with hle | hle
    · simp only [max_eq_right hle, min_eq_left hle]; linarith
    · simp only [max_eq_left hle, min_eq_right hle]; linarith
  · have hmax_ge : (1 / 2 : ℝ) ≤ max t (1 - t) := by
      rcases le_total t (1 / 2) with hle | hle
      · exact le_trans (by linarith) (le_max_right t (1 - t))
      · exact le_trans hle (le_max_left t (1 - t))
    have h1b : 0 ≤ 1 - β := by linarith
    have hcalc : max v w = (1 - β) * (max t (1 - t) / 2) + β / 4 := by
      rcases le_total t (1 - t) with hle | hle
      · have hvw : v ≤ w := by dsimp only [v, w]; nlinarith
        simp [max_eq_right hle, max_eq_right hvw, v, w]
      · have hvw : w ≤ v := by dsimp only [v, w]; nlinarith
        simp [max_eq_left hle, max_eq_left hvw, v, w]
    have hmul : (1 - β) / 4 ≤ (1 - β) * (max t (1 - t) / 2) := by
      have h1 : (1 - β) * ((1 / 2 : ℝ) / 2) ≤ (1 - β) * (max t (1 - t) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h1b
      linarith [show (1 - β) * ((1 / 2 : ℝ) / 2) = (1 - β) / 4 by ring]
    calc (1 / 4 : ℝ) = (1 - β) / 4 + β / 4 := by ring
      _ ≤ (1 - β) * (max t (1 - t) / 2) + β / 4 := by linarith
      _ = max v w := hcalc.symm
  · have hv_le : v ≤ (2 - β) / 4 := by dsimp only [v]; nlinarith
    have hw_le : w ≤ (2 - β) / 4 := by dsimp only [w]; nlinarith
    exact max_le hv_le hw_le
  · intro hH
    have heq := inducedObsA_blockDepolarizingChannel hβ0 hβ1 hφ
    dsimp only at heq
    convert sortedEigvals_diag_vwwv v w (heq ▸ hH)

theorem sortedEigvals_inducedObsB_blockDepolarizingChannel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {φ : Fin 4 → ℂ} (hφ : IsUnitVec φ) :
    ∃ a b : ℝ,
      0 ≤ b ∧ b ≤ a ∧ a + b = 1 / 2 ∧
      1 / 4 ≤ a ∧ a ≤ (2 - β) / 4 ∧
      ∀ hH : (CStarMatrix.ofMatrix.symm
        (inducedObsB (blockDepolarizingChannel hβ0 hβ1) φ)).IsHermitian,
        sortedEigvals (CStarMatrix.ofMatrix.symm
          (inducedObsB (blockDepolarizingChannel hβ0 hβ1) φ)) hH = ![a, a, b, b] := by
  simpa only [inducedObsA_def, inducedObsB_def] using
    sortedEigvals_inducedObsA_blockDepolarizingChannel hβ0 hβ1 hφ

end BlockDepolarizingChannel

/-! ### Binary-Pair Entropy Function and KKT Pair-Weight Bounds (Appendix F) -/

section NumericalExperiments

/-- Binary-pair entropy `s(τ) = log 2 - τ log τ - (1 - τ) log (1 - τ)` governing the
four-dimensional Schmidt weights `(τ/2, τ/2, (1 - τ)/2, (1 - τ)/2)` in Propositions 1 & 2
(`main.tex:673-676`, `main.tex:1236-1245`). -/
@[expose] def binaryPairEntropy (τ : ℝ) : ℝ :=
  Real.log 2 - τ * Real.log τ - (1 - τ) * Real.log (1 - τ)

theorem binaryPairEntropy_eq_shannonEntropyVec {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    shannonEntropyVec ![τ / 2, τ / 2, (1 - τ) / 2, (1 - τ) / 2] = binaryPairEntropy τ := by
  simp only [shannonEntropyVec_def, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Real.negMulLog_def, binaryPairEntropy]
  have hterm (x : ℝ) (hx0 : 0 ≤ x) :
      -(x / 2) * Real.log (x / 2) = (x / 2) * Real.log 2 - (x / 2) * Real.log x := by
    rcases eq_or_lt_of_le hx0 with rfl | hpos
    · simp
    · rw [Real.log_div hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      ring
  rw [hterm τ hτ0, hterm (1 - τ) (by linarith)]
  ring

theorem binaryPairEntropy_half : binaryPairEntropy (1 / 2) = Real.log 4 := by
  have h1 := binaryPairEntropy_eq_shannonEntropyVec (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hu : (![(1 / 2 : ℝ) / 2, (1 / 2) / 2, (1 - 1 / 2) / 2, (1 - 1 / 2) / 2] : Fin 4 → ℝ) =
      fun _ : Fin (Nat.succ 3) ↦ ((Nat.succ 3 : ℕ) : ℝ)⁻¹ := by
    ext j; fin_cases j <;> norm_num
  rw [← h1, hu, shannonEntropyVec_uniform (Nat.succ_pos 3)]
  norm_num

theorem binaryPairEntropy_one : binaryPairEntropy 1 = Real.log 2 := by
  simp [binaryPairEntropy]

theorem binaryPairEntropy_strictAntiOn : StrictAntiOn binaryPairEntropy (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [binaryPairEntropy_one]
    simp only [binaryPairEntropy]
    have hx_pos : 0 < x := by linarith [hx.1]
    have h1x_pos : 0 < 1 - x := by linarith
    have hlog1 : Real.log x < 0 := Real.log_neg hx_pos hxy
    have hlog2 : Real.log (1 - x) < 0 := Real.log_neg h1x_pos (by linarith)
    nlinarith
  · have hx0 : 0 < x := by linarith [hx.1]
    have h1x0 : 0 < 1 - x := by linarith
    have hy0 : 0 < y := by linarith [hy.1]
    have h1y0 : 0 < 1 - y := by linarith
    let px : Fin 4 → ℝ := ![x / 2, x / 2, (1 - x) / 2, (1 - x) / 2]
    let py : Fin 4 → ℝ := ![y / 2, y / 2, (1 - y) / 2, (1 - y) / 2]
    have hpx_pos : ∀ j, 0 < px j := fun j ↦ by fin_cases j <;> dsimp [px] <;> linarith
    have hpx1 : ∑ j, px j = 1 := by simp [px, Fin.sum_univ_four]; ring
    have hpy0 : ∀ j, 0 ≤ py j := fun j ↦ by fin_cases j <;> dsimp [py] <;> linarith
    have hpy1 : ∑ j, py j = 1 := by simp [py, Fin.sum_univ_four]; ring
    have hne : py ≠ px := by
      intro heq
      have h0 := congr_fun heq 0
      dsimp [px, py] at h0
      linarith
    have hkl := klDiv_pos_of_ne hpy0 hpy1 hpx_pos hpx1 hne
    have hkl_eq :
        ∑ j : Fin 4, (if py j = 0 then 0 else py j * Real.log (py j / px j)) =
          binaryPairEntropy x - binaryPairEntropy y - (y - x) * Real.log (x / (1 - x)) := by
      simp only [Fin.sum_univ_four, px, py, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        (by linarith : y / 2 ≠ 0), (by linarith : (1 - y) / 2 ≠ 0), ite_false]
      have hdiv1 : (y / 2) / (x / 2) = y / x := by field_simp
      have hdiv2 : ((1 - y) / 2) / ((1 - x) / 2) = (1 - y) / (1 - x) := by field_simp
      rw [hdiv1, hdiv2, Real.log_div hy0.ne' hx0.ne', Real.log_div h1y0.ne' h1x0.ne',
        Real.log_div hx0.ne' h1x0.ne']
      simp only [binaryPairEntropy]
      ring
    have hge1 : 1 ≤ x / (1 - x) := (one_le_div h1x0).mpr (by linarith [hx.1])
    have hlog_nonneg : 0 ≤ Real.log (x / (1 - x)) := Real.log_nonneg hge1
    have hprod_nonneg : 0 ≤ (y - x) * Real.log (x / (1 - x)) :=
      mul_nonneg (by linarith) hlog_nonneg
    linarith

/-- Existence and uniqueness of `τ ∈ (1 / 2, 1)` solving `binaryPairEntropy τ = s` for
`Real.log 2 < s < Real.log 4` (Propositions 1 & 2, Appendix F, `main.tex:1241`). -/
theorem exists_unique_binaryPairEntropy {s : ℝ} (hs_lo : Real.log 2 < s) (hs_hi : s < Real.log 4) :
    ∃! τ : ℝ, 1 / 2 < τ ∧ τ < 1 ∧ binaryPairEntropy τ = s := by
  have hcont : ContinuousOn binaryPairEntropy (Set.Icc (1 / 2) 1) := by
    have h1 : Continuous fun τ : ℝ ↦ Real.log 2 + Real.negMulLog τ + Real.negMulLog (1 - τ) :=
      (continuous_const.add Real.continuous_negMulLog).add
        (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
    have heq : (fun τ : ℝ ↦ Real.log 2 + Real.negMulLog τ + Real.negMulLog (1 - τ)) =
        binaryPairEntropy := by
      ext τ; simp [binaryPairEntropy, Real.negMulLog_def]; ring
    rw [← heq]
    exact h1.continuousOn
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont
    ⟨binaryPairEntropy_one ▸ hs_lo.le, binaryPairEntropy_half ▸ hs_hi.le⟩
  have hτ_gt : 1 / 2 < τ := by
    rcases eq_or_lt_of_le hτ_mem.1 with rfl | hgt
    · rw [binaryPairEntropy_half] at hτ_eq; linarith
    · exact hgt
  have hτ_lt : τ < 1 := by
    rcases eq_or_lt_of_le hτ_mem.2 with rfl | hlt
    · rw [binaryPairEntropy_one] at hτ_eq; linarith
    · exact hlt
  refine ⟨τ, ⟨hτ_gt, hτ_lt, hτ_eq⟩, ?_⟩
  rintro τ' ⟨hτ'gt, hτ'lt, hτ'eq⟩
  rcases lt_trichotomy τ' τ with hlt | rfl | hgt
  · have := binaryPairEntropy_strictAntiOn ⟨hτ'gt.le, hτ'lt.le⟩ hτ_mem hlt; linarith
  · rfl
  · have := binaryPairEntropy_strictAntiOn hτ_mem ⟨hτ'gt.le, hτ'lt.le⟩ hgt; linarith

/-- Existence and uniqueness of `τ ∈ [1 / 2, 1)` solving `binaryPairEntropy τ = s` for
`Real.log 2 < s ≤ Real.log 4` (including `s = Real.log 4` with `τ = 1 / 2`). -/
theorem exists_unique_binaryPairEntropy_Icc {s : ℝ}
    (hs_lo : Real.log 2 < s) (hs_hi : s ≤ Real.log 4) :
    ∃! τ : ℝ, 1 / 2 ≤ τ ∧ τ < 1 ∧ binaryPairEntropy τ = s := by
  rcases lt_or_eq_of_le hs_hi with hs_lt | rfl
  · obtain ⟨τ, ⟨hτ_lo, hτ_hi, hτ_eq⟩, hτ_uniq⟩ := exists_unique_binaryPairEntropy hs_lo hs_lt
    refine ⟨τ, ⟨hτ_lo.le, hτ_hi, hτ_eq⟩, ?_⟩
    rintro τ' ⟨hτ'_lo, hτ'_hi, hτ'_eq⟩
    rcases eq_or_lt_of_le hτ'_lo with hhalf | hτ'_gt
    · rw [← hhalf, binaryPairEntropy_half] at hτ'_eq
      linarith
    · exact hτ_uniq τ' ⟨hτ'_gt, hτ'_hi, hτ'_eq⟩
  · refine ⟨1 / 2, ⟨le_rfl, by norm_num, binaryPairEntropy_half⟩, ?_⟩
    rintro τ' ⟨hτ'_lo, hτ'_hi, hτ'_eq⟩
    rcases eq_or_lt_of_le hτ'_lo with hhalf | hτ'_gt
    · exact hhalf.symm
    · have hlt := binaryPairEntropy_strictAntiOn
        ⟨le_rfl, by norm_num⟩ ⟨hτ'_lo, hτ'_hi.le⟩ hτ'_gt
      rw [binaryPairEntropy_half, hτ'_eq] at hlt
      exact absurd hlt (lt_irrefl _)

/-- Monotonic decrease of the binary-pair parameter `τ` as the entanglement entropy `s`
increases on `(log 2, log 4]`. -/
theorem binaryPairEntropy_inv_strictAnti {τ₁ τ₂ : ℝ}
    (h1_lo : 1 / 2 ≤ τ₁) (h1_hi : τ₁ < 1) (h2_lo : 1 / 2 ≤ τ₂) (h2_hi : τ₂ < 1)
    (hs : binaryPairEntropy τ₁ < binaryPairEntropy τ₂) : τ₂ < τ₁ := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact absurd hs (lt_irrefl _)
  · have hanti := binaryPairEntropy_strictAntiOn ⟨h1_lo, h1_hi.le⟩ ⟨h2_lo, h2_hi.le⟩ hlt
    exact absurd (hs.trans hanti) (lt_irrefl _)

/-- KKT upper bound on `jMax` for block-depolarizing pair spectra `![a₁, a₁, b₁, b₁]` and
`![a₂, a₂, b₂, b₂]` at entropy level `s = binaryPairEntropy τ` (Appendix F,
`main.tex:1236-1241`). -/
theorem jMax_le_of_pair_weights
    (ℰA ℰB : QuantumInformation.QuantumChannel (Fin 4) (Fin 4))
    {φA φB : Fin 4 → ℂ} (_ : IsUnitVec φA) (_ : IsUnitVec φB)
    {a₁ b₁ a₂ b₂ τ : ℝ} (hb₁0 : 0 ≤ b₁) (hb₁a₁ : b₁ ≤ a₁) (hb₂0 : 0 ≤ b₂) (hb₂a₂ : b₂ ≤ a₂)
    (hτ_lo : 1 / 2 < τ) (hτ_hi : τ < 1)
    (heigA : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)).IsHermitian,
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)) hH = ![a₁, a₁, b₁, b₁])
    (heigB : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)).IsHermitian,
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)) hH = ![a₂, a₂, b₂, b₂]) :
    jMax (inducedObsAB ℰA ℰB φA φB) (binaryPairEntropy τ) ≤
      τ * (a₁ * a₂) + (1 - τ) * (b₁ * b₂) := by
  let s := binaryPairEntropy τ
  have hs_hi : s ≤ Real.log ((3 + 1 : ℕ) : ℝ) := by
    have hlt := binaryPairEntropy_strictAntiOn
      ⟨le_rfl, by norm_num⟩ ⟨hτ_lo.le, hτ_hi.le⟩ hτ_lo
    rw [binaryPairEntropy_half] at hlt
    exact (by norm_num : (4 : ℝ) = ((3 + 1 : ℕ) : ℝ)) ▸ hlt.le
  rw [jMax_def]
  refine csSup_le ((nonempty_entangledPureSet_fin (Nat.succ_pos 3) hs_hi).image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  obtain ⟨lam, hlam0, _, hlam1, hent, hle_sum⟩ :=
    privacyEnergy_inducedObsAB_le_sum_mu ℰA ℰB φA φB hψ
  let μ : Fin 4 → ℝ := ![a₁ * a₂, a₁ * a₂, b₁ * b₂, b₁ * b₂]
  have hμ_eq :
      muVec
        (sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA))
          (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
        (sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB))
          (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1) = μ := by
    rw [heigA _, heigB _]
    ext j; fin_cases j <;> simp [muVec_def, μ]
  rw [hμ_eq] at hle_sum
  let lamStar : Fin 4 → ℝ := ![τ / 2, τ / 2, (1 - τ) / 2, (1 - τ) / 2]
  have hM_ge : b₁ * b₂ ≤ a₁ * a₂ := mul_le_mul hb₁a₁ hb₂a₂ hb₂0 (hb₁0.trans hb₁a₁)
  have hlog_diff : 0 < Real.log τ - Real.log (1 - τ) :=
    sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  let xi : ℝ := (a₁ * a₂ - b₁ * b₂) / (Real.log τ - Real.log (1 - τ))
  let nu : ℝ := a₁ * a₂ - xi * (1 + Real.log (τ / 2))
  have hxi0 : 0 ≤ xi := div_nonneg (sub_nonneg.mpr hM_ge) hlog_diff.le
  have hlamStar0 : ∀ j, 0 ≤ lamStar j := fun j ↦ by fin_cases j <;> dsimp [lamStar] <;> linarith
  have hlamStar1 : ∑ j, lamStar j = 1 := by simp [lamStar, Fin.sum_univ_four]; ring
  have hlamStar_ent : shannonEntropyVec lamStar = s :=
    binaryPairEntropy_eq_shannonEntropyVec (by linarith) (by linarith)
  have hstat : ∀ j : Fin 4,
      μ j = nu - 0 + xi * (if 0 < lamStar j then 1 + Real.log (lamStar j) else 0) := by
    intro j
    have hld : Real.log ((1 - τ) / 2) - Real.log (τ / 2) = Real.log (1 - τ) - Real.log τ := by
      rw [Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num)]
      ring
    have hmul : xi * (Real.log (1 - τ) - Real.log τ) = -(a₁ * a₂ - b₁ * b₂) := by
      dsimp only [xi]
      have : Real.log (1 - τ) - Real.log τ = -(Real.log τ - Real.log (1 - τ)) := by ring
      rw [this, mul_neg, div_mul_cancel₀ _ hlog_diff.ne']
    have hpos_j : 0 < lamStar j := by fin_cases j <;> dsimp [lamStar] <;> linarith
    split_ifs
    fin_cases j
    · change a₁ * a₂ = a₁ * a₂ - xi * (1 + Real.log (τ / 2)) - 0 + xi * (1 + Real.log (τ / 2))
      ring
    · change a₁ * a₂ = a₁ * a₂ - xi * (1 + Real.log (τ / 2)) - 0 + xi * (1 + Real.log (τ / 2))
      ring
    · change b₁ * b₂ = a₁ * a₂ - xi * (1 + Real.log (τ / 2)) - 0 + xi * (1 + Real.log ((1 - τ) / 2))
      calc b₁ * b₂ = a₁ * a₂ + -(a₁ * a₂ - b₁ * b₂) := by ring
        _ = a₁ * a₂ + xi * (Real.log (1 - τ) - Real.log τ) := by rw [hmul]
        _ = a₁ * a₂ + xi * (Real.log ((1 - τ) / 2) - Real.log (τ / 2)) := by rw [hld]
        _ = a₁ * a₂ - xi * (1 + Real.log (τ / 2)) - 0 + xi * (1 + Real.log ((1 - τ) / 2)) := by ring
    · change b₁ * b₂ = a₁ * a₂ - xi * (1 + Real.log (τ / 2)) - 0 + xi * (1 + Real.log ((1 - τ) / 2))
      calc b₁ * b₂ = a₁ * a₂ + -(a₁ * a₂ - b₁ * b₂) := by ring
        _ = a₁ * a₂ + xi * (Real.log (1 - τ) - Real.log τ) := by rw [hmul]
        _ = a₁ * a₂ + xi * (Real.log ((1 - τ) / 2) - Real.log (τ / 2)) := by rw [hld]
        _ = a₁ * a₂ - xi * (1 + Real.log (τ / 2)) - 0 + xi * (1 + Real.log ((1 - τ) / 2)) := by ring
  have hkkt := kkt_simplex_max_sufficient μ lamStar s nu xi (fun _ ↦ 0)
    hstat (fun j hj ↦ by fin_cases j <;> dsimp [lamStar] at hj <;> linarith)
    hlamStar0 hlamStar1 (fun _ ↦ le_rfl) hxi0 (fun _ ↦ zero_mul _)
    (by rw [hlamStar_ent, sub_self, mul_zero]) hlam0 hlam1 hent
  refine hle_sum.trans (hkkt.trans_eq ?_)
  simp [μ, lamStar, Fin.sum_univ_four]
  ring

/-- KKT upper bound on `jMax` for block-depolarizing pair spectra `![a₁, a₁, b₁, b₁]` and
`![a₂, a₂, b₂, b₂]` at entropy level `s = binaryPairEntropy τ` for `τ ∈ [1 / 2, 1)`. -/
theorem jMax_le_of_pair_weights_Icc
    (ℰA ℰB : QuantumInformation.QuantumChannel (Fin 4) (Fin 4))
    {φA φB : Fin 4 → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB)
    {a₁ b₁ a₂ b₂ τ : ℝ} (hb₁0 : 0 ≤ b₁) (hb₁a₁ : b₁ ≤ a₁) (hb₂0 : 0 ≤ b₂) (hb₂a₂ : b₂ ≤ a₂)
    (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ < 1)
    (heigA : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)).IsHermitian,
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)) hH = ![a₁, a₁, b₁, b₁])
    (heigB : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)).IsHermitian,
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)) hH = ![a₂, a₂, b₂, b₂]) :
    jMax (inducedObsAB ℰA ℰB φA φB) (binaryPairEntropy τ) ≤
      τ * (a₁ * a₂) + (1 - τ) * (b₁ * b₂) := by
  rcases eq_or_lt_of_le hτ_lo with hhalf | hτ_gt
  · rw [← hhalf, binaryPairEntropy_half]
    have hmax := (theorem_max_product ℰA ℰB hφA hφB).2.2
    rw [heigA _, heigB _] at hmax
    have h4 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
    rw [h4] at hmax
    have hsum : ∑ j : Fin 4, muVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂] j =
        a₁ * a₂ + a₁ * a₂ + b₁ * b₂ + b₁ * b₂ := by
      simp [Fin.sum_univ_four, muVec_def]
    rw [hsum] at hmax
    rw [hmax]
    exact le_of_eq (by ring)
  · exact jMax_le_of_pair_weights ℰA ℰB hφA hφB hb₁0 hb₁a₁ hb₂0 hb₂a₂ hτ_gt hτ_hi heigA heigB

/-- KKT lower bound on `jMin` via `jMinRelaxed` for block-depolarizing pair spectra
`![a₁, a₁, b₁, b₁]` and `![a₂, a₂, b₂, b₂]` at entropy level `s = binaryPairEntropy τ`
(Appendix F, `main.tex:1241-1245`). -/
theorem jMin_ge_of_pair_weights
    (ℰA ℰB : QuantumInformation.QuantumChannel (Fin 4) (Fin 4))
    {φA φB : Fin 4 → ℂ} (_ : IsUnitVec φA) (_ : IsUnitVec φB)
    {a₁ b₁ a₂ b₂ τ : ℝ} (_ : 0 ≤ b₁) (hb₁a₁ : b₁ ≤ a₁) (hb₂0 : 0 ≤ b₂) (_ : b₂ ≤ a₂)
    (hτ_lo : 1 / 2 < τ) (hτ_hi : τ < 1)
    (heigA : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)).IsHermitian,
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)) hH = ![a₁, a₁, b₁, b₁])
    (heigB : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)).IsHermitian,
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)) hH = ![a₂, a₂, b₂, b₂]) :
    (1 - τ) * (a₁ * b₂) + τ * (b₁ * b₂) ≤
      jMin (inducedObsAB ℰA ℰB φA φB) (binaryPairEntropy τ) := by
  let s := binaryPairEntropy τ
  have hs_hi : s ≤ Real.log (3 + 1 : ℝ) := by
    have hlt := binaryPairEntropy_strictAntiOn
      ⟨le_rfl, by norm_num⟩ ⟨hτ_lo.le, hτ_hi.le⟩ hτ_lo
    rw [binaryPairEntropy_half] at hlt
    exact (by norm_num : (4 : ℝ) = 3 + 1) ▸ hlt.le
  have hrel := jMin_inducedObsAB_ge_jMinRelaxed ℰA ℰB φA φB hs_hi
  dsimp only at hrel
  let μt : Fin 4 → ℝ := ![a₁ * b₂, a₁ * b₂, b₁ * b₂, b₁ * b₂]
  have hμt_eq :
      muTildeVec
        (sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA))
          (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
        (sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB))
          (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1) = μt := by
    rw [heigA _, heigB _]
    ext j; fin_cases j <;> simp [muTildeVec_def, μt]
  rw [hμt_eq] at hrel
  have horder : b₁ * b₂ ≤ a₁ * b₂ := mul_le_mul_of_nonneg_right hb₁a₁ hb₂0
  have hlog_diff : 0 < Real.log τ - Real.log (1 - τ) :=
    sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  have hld : Real.log ((1 - τ) / 2) - Real.log (τ / 2) = Real.log (1 - τ) - Real.log τ := by
    rw [Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num)]
    ring
  let p := a₁ * b₂
  let q := b₁ * b₂
  let lamStar : Fin 4 → ℝ := ![(1 - τ) / 2, (1 - τ) / 2, τ / 2, τ / 2]
  let xi : ℝ := (p - q) / (Real.log τ - Real.log (1 - τ))
  let nu : ℝ := q + xi * (1 + Real.log (τ / 2))
  have hxi0 : 0 ≤ xi := div_nonneg (sub_nonneg.mpr horder) hlog_diff.le
  have hlamStar0 : ∀ j, 0 ≤ lamStar j := fun j ↦ by fin_cases j <;> dsimp [lamStar] <;> linarith
  have hlamStar1 : ∑ j, lamStar j = 1 := by simp [lamStar, Fin.sum_univ_four]; ring
  have hlamStar_ent : shannonEntropyVec lamStar = s := by
    have heq : shannonEntropyVec lamStar =
        shannonEntropyVec ![τ / 2, τ / 2, (1 - τ) / 2, (1 - τ) / 2] := by
      simp [shannonEntropyVec_def, lamStar, Fin.sum_univ_four]; ring
    rw [heq]
    exact binaryPairEntropy_eq_shannonEntropyVec (by linarith) (by linarith)
  have hstat : ∀ j : Fin 4,
      μt j = nu + 0 - xi * (if 0 < lamStar j then 1 + Real.log (lamStar j) else 0) := by
    intro j
    have hmul : xi * (Real.log (1 - τ) - Real.log τ) = -(p - q) := by
      dsimp only [xi]
      have : Real.log (1 - τ) - Real.log τ = -(Real.log τ - Real.log (1 - τ)) := by ring
      rw [this, mul_neg, div_mul_cancel₀ _ hlog_diff.ne']
    have hpos_j : 0 < lamStar j := by fin_cases j <;> dsimp [lamStar] <;> linarith
    split_ifs
    fin_cases j
    · change a₁ * b₂ = q + xi * (1 + Real.log (τ / 2)) + 0 - xi * (1 + Real.log ((1 - τ) / 2))
      calc p = q - -(p - q) := by ring
        _ = q - xi * (Real.log (1 - τ) - Real.log τ) := by rw [hmul]
        _ = q - xi * (Real.log ((1 - τ) / 2) - Real.log (τ / 2)) := by rw [hld]
        _ = q + xi * (1 + Real.log (τ / 2)) + 0 - xi * (1 + Real.log ((1 - τ) / 2)) := by ring
    · change a₁ * b₂ = q + xi * (1 + Real.log (τ / 2)) + 0 - xi * (1 + Real.log ((1 - τ) / 2))
      calc p = q - -(p - q) := by ring
        _ = q - xi * (Real.log (1 - τ) - Real.log τ) := by rw [hmul]
        _ = q - xi * (Real.log ((1 - τ) / 2) - Real.log (τ / 2)) := by rw [hld]
        _ = q + xi * (1 + Real.log (τ / 2)) + 0 - xi * (1 + Real.log ((1 - τ) / 2)) := by ring
    · change b₁ * b₂ = q + xi * (1 + Real.log (τ / 2)) + 0 - xi * (1 + Real.log (τ / 2))
      ring
    · change b₁ * b₂ = q + xi * (1 + Real.log (τ / 2)) + 0 - xi * (1 + Real.log (τ / 2))
      ring
  have hlow : ∑ j : Fin 4, μt j * lamStar j ≤ jMinRelaxed μt s := by
    rw [jMinRelaxed_def]
    refine le_csInf ⟨_, ⟨lamStar, hlamStar0, hlamStar1, hlamStar_ent.ge, rfl⟩⟩ ?_
    rintro _ ⟨lam', hlam'0, hlam'1, hent', rfl⟩
    exact kkt_simplex_min_sufficient μt lamStar s nu xi (fun _ ↦ 0)
      hstat (fun j hj ↦ by fin_cases j <;> dsimp [lamStar] at hj <;> linarith)
      hlamStar0 hlamStar1 (fun _ ↦ le_rfl) hxi0 (fun _ ↦ zero_mul _)
      (by rw [hlamStar_ent, sub_self, mul_zero]) hlam'0 hlam'1 hent'
  have hval : (1 - τ) * (a₁ * b₂) + τ * (b₁ * b₂) = ∑ j : Fin 4, μt j * lamStar j := by
    simp [μt, lamStar, Fin.sum_univ_four]
    ring
  rw [hval]
  exact hlow.trans hrel

/-- KKT lower bound on `jMin` via `jMinRelaxed` for block-depolarizing pair spectra
`![a₁, a₁, b₁, b₁]` and `![a₂, a₂, b₂, b₂]` at entropy level `s = binaryPairEntropy τ` for
`τ ∈ [1 / 2, 1)`. -/
theorem jMin_ge_of_pair_weights_Icc
    (ℰA ℰB : QuantumInformation.QuantumChannel (Fin 4) (Fin 4))
    {φA φB : Fin 4 → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB)
    {a₁ b₁ a₂ b₂ τ : ℝ} (hb₁0 : 0 ≤ b₁) (hb₁a₁ : b₁ ≤ a₁) (hb₂0 : 0 ≤ b₂) (hb₂a₂ : b₂ ≤ a₂)
    (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ < 1)
    (heigA : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)).IsHermitian,
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)) hH = ![a₁, a₁, b₁, b₁])
    (heigB : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)).IsHermitian,
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)) hH = ![a₂, a₂, b₂, b₂]) :
    (1 - τ) * (a₁ * b₂) + τ * (b₁ * b₂) ≤
      jMin (inducedObsAB ℰA ℰB φA φB) (binaryPairEntropy τ) := by
  rcases eq_or_lt_of_le hτ_lo with hhalf | hτ_gt
  · rw [← hhalf, binaryPairEntropy_half]
    obtain ⟨hrel_eq, hrel_le⟩ := theorem_min_product_relaxed_log_card ℰA ℰB hφA hφB
    rw [heigA _, heigB _] at hrel_eq hrel_le
    rw [hrel_eq] at hrel_le
    have h4 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
    rw [h4] at hrel_le
    have hsum : ∑ j : Fin 4, muTildeVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂] j =
        a₁ * b₂ + a₁ * b₂ + b₁ * b₂ + b₁ * b₂ := by
      simp [Fin.sum_univ_four, muTildeVec_def]
    rw [hsum] at hrel_le
    refine le_trans ?_ hrel_le
    exact le_of_eq (by ring)
  · exact jMin_ge_of_pair_weights ℰA ℰB hφA hφB hb₁0 hb₁a₁ hb₂0 hb₂a₂ hτ_gt hτ_hi heigA heigB

end NumericalExperiments

end Papers.arxiv_2601_19126
