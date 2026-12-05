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

public import Papers.arxiv_2602_10589.BlockEncoding

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Diagonal Sinusoidal Matrices and Single-Ancilla Block Encoding (Section 2.1)

This module formalizes Section 2.1 of Zecchi et al., *Block encoding of sparse matrices with a
periodic diagonal structure* (`arXiv:2602.10589v1`), covering:

- Diagonal sinusoidal matrices $C(\omega, \phi)$ and $S(\omega, \phi)$ (`eq:cos_matrix`,
  `eq:sin_matrix`), the diagonal phase unitary $V(\omega, \phi)$ (`eq:V`, `eq:Vact`), and
  $2\pi$-periodicity in $\omega$.
- Little-endian binary expansion of computational basis states, the decomposition of $V(\omega)$
  into $n$ single-qubit phase gates $P(2^q \omega)$ (`eq:unitary_phase_V`, `fig:prodP`), and the
  small-frequency phase-gate truncation bound (`main.tex` line 127).
- Theorem 1 (`thm:be`, `eq:UA_general`, `fig:circuit`): exact $(1, 1)$-block encoding of
  $C(\omega, \phi)$ via $(H \otimes I)(I \otimes V(\omega, \phi)^\dagger)
  (|0\rangle\langle 0| \otimes V(2\omega, 2\phi) + |1\rangle\langle 1| \otimes I)(H \otimes I)$,
  together with the output superposition `eq:resultbe`.
- Pauli-$Y$ ancilla variant block-encoding $S(\omega, \phi)$ (`eq:resultbe2`), ancilla measurement
  probabilities $p_0, p_1$ (`eq:188`–`eq:190`), bridge to `QuantumInformation.postSelectProb`,
  uniform superposition probability formula, and the multi-target CNOT conjugation identity
  (`fig:circuit_new`).

## Main declarations

- `Papers.arxiv_2602_10589.cosDiagMatC_add_I_smul_sinDiagMatC`,
  `Papers.arxiv_2602_10589.cosDiagMat_add_two_pi`,
  `Papers.arxiv_2602_10589.sinDiagMat_add_two_pi`,
  `Papers.arxiv_2602_10589.diagPhaseUnitMat_add_two_pi`: Euler decompositions and
  $2\pi$-periodicity of $C(\omega, \phi)$, $S(\omega, \phi)$, and $V(\omega, \phi)$.
- `Papers.arxiv_2602_10589.diagPhaseUnitMat_eq_prod_singleQubitPhase`,
  `Papers.arxiv_2602_10589.diagPhaseUnitMat_succ_eq_qubitKron`,
  `Papers.arxiv_2602_10589.diagPhaseUnitMatTrunc`,
  `Papers.arxiv_2602_10589.l2_opNorm_diagPhaseUnitMat_sub_trunc`,
  `Papers.arxiv_2602_10589.exists_diagPhaseUnitMatTrunc_error_le`: single-qubit phase-gate
  factorization (`eq:unitary_phase_V`) and small-frequency truncation operator-norm bound.
- `Papers.arxiv_2602_10589.cosBlockEncodingCircuit`,
  `Papers.arxiv_2602_10589.cosBlockEncodingCircuit_eq_UA_general`,
  `Papers.arxiv_2602_10589.cosBlockEncodingCircuit_isBlockEncoding`: Theorem 1 (`thm:be`)
  establishing exact $(1, 1)$-block encoding of $C(\omega)$ (and $C(\omega, \phi)$).
- `Papers.arxiv_2602_10589.sinBlockEncodingCircuit`,
  `Papers.arxiv_2602_10589.sinBlockEncodingCircuit_isBlockEncoding`: Pauli-$Y$ ancilla variant
  block-encoding $S(\omega, \phi)$ (`eq:resultbe2`).
- `Papers.arxiv_2602_10589.ancillaZeroProb`, `Papers.arxiv_2602_10589.ancillaOneProb`,
  `Papers.arxiv_2602_10589.ancillaZeroProb_eq_postSelectProb`,
  `Papers.arxiv_2602_10589.ancillaZeroProb_uniformState`: ancilla post-selection probabilities
  (`eq:188`–`eq:190`), `QuantumInformation.postSelectProb` bridge, and uniform superposition values.
- `Papers.arxiv_2602_10589.bitComplementMat`, `Papers.arxiv_2602_10589.cnotAllTargets`,
  `Papers.arxiv_2602_10589.bitComplementMat_conj_diagPhaseUnitMat`: bitwise complement and
  multi-target CNOT conjugation (`fig:circuit_new`).

## Source correspondence

- `main.tex` (`arXiv:2602.10589v1`), Section 2.1:
  - Equations `\eqref{eq:cos_matrix}`–`\eqref{eq:unitary_phase_V}`, Figure `\ref{fig:prodP}`
  - Small-frequency phase-gate truncation (`main.tex` line 127)
  - Theorem `\ref{thm:be}`, Equations `\eqref{eq:UA_general}`–`\eqref{eq:resultbe2}`,
    Figure `\ref{fig:circuit}`
  - Measurement probability formulas (`main.tex` lines 188–190) and Figure `\ref{fig:plot_compare}`
  - Figure `\ref{fig:circuit_new}` (`main.tex` lines 199–216)

## Formalization Notes

- Figure `fig:circuit_new` (`main.tex` lines 199–216) omits a single-qubit phase rotation
  $P(-(2^n - 1)\omega)$ on the ancilla qubit between the two multi-target CNOT gates; see
  `Papers/arxiv_2602_10589/ErrataWitnesses.lean` and `Papers/arxiv_2602_10589/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2602_10589

open scoped Matrix Kronecker Matrix.Norms.L2Operator

/-! ### 1. Diagonal sinusoidal matrices, phase unitary `V(ω, φ)`, and `2π`-periodicity -/

/-- Euler decomposition $C(\omega, \phi) + \mathrm{i} S(\omega, \phi) = V(\omega, \phi)$
(`main.tex` line 101). -/
theorem cosDiagMatC_add_I_smul_sinDiagMatC (n : ℕ) (ω φ : ℝ) :
    cosDiagMatC n ω φ + Complex.I • sinDiagMatC n ω φ = diagPhaseUnitMat n ω φ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, cosDiagMatC_apply, sinDiagMatC_apply,
    diagPhaseUnitMat_apply, smul_eq_mul]
  split_ifs with h
  · rw [mul_comm Complex.I (((i.val : ℝ) * ω + φ : ℝ) : ℂ), Complex.exp_mul_I]
    norm_cast
    ring
  · simp

/-- Conjugate Euler decomposition
$C(\omega, \phi) - \mathrm{i} S(\omega, \phi) = V(-\omega, -\phi)$. -/
theorem cosDiagMatC_sub_I_smul_sinDiagMatC (n : ℕ) (ω φ : ℝ) :
    cosDiagMatC n ω φ - Complex.I • sinDiagMatC n ω φ = diagPhaseUnitMat n (-ω) (-φ) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, cosDiagMatC_apply, sinDiagMatC_apply,
    diagPhaseUnitMat_apply, smul_eq_mul]
  split_ifs with h
  · rw [mul_comm Complex.I (((i.val : ℝ) * -ω + -φ : ℝ) : ℂ), Complex.exp_mul_I]
    norm_cast
    have harg : (i.val : ℝ) * -ω + -φ = -((i.val : ℝ) * ω + φ) := by ring
    rw [harg, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  · simp

/-- Real part isolation:
$C(\omega, \phi) = \frac{1}{2}(V(\omega, \phi) + V(-\omega, -\phi))$. -/
theorem cosDiagMatC_eq_half_add_diagPhaseUnitMat (n : ℕ) (ω φ : ℝ) :
    cosDiagMatC n ω φ =
      ((1 / 2 : ℝ) : ℂ) • (diagPhaseUnitMat n ω φ + diagPhaseUnitMat n (-ω) (-φ)) := by
  rw [← cosDiagMatC_add_I_smul_sinDiagMatC, ← cosDiagMatC_sub_I_smul_sinDiagMatC]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  ring

/-- Imaginary part isolation:
$\mathrm{i} S(\omega, \phi) = \frac{1}{2}(V(\omega, \phi) - V(-\omega, -\phi))$. -/
theorem I_smul_sinDiagMatC_eq_half_sub_diagPhaseUnitMat (n : ℕ) (ω φ : ℝ) :
    Complex.I • sinDiagMatC n ω φ =
      ((1 / 2 : ℝ) : ℂ) • (diagPhaseUnitMat n ω φ - diagPhaseUnitMat n (-ω) (-φ)) := by
  rw [← cosDiagMatC_add_I_smul_sinDiagMatC, ← cosDiagMatC_sub_I_smul_sinDiagMatC]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  ring

/-- Action of $V(\omega, \phi)$ on a computational basis vector $|k\rangle$ (`eq:Vact`). -/
theorem diagPhaseUnitMat_mulVec_single (n : ℕ) (ω φ : ℝ) (k : Fin (2 ^ n)) :
    diagPhaseUnitMat n ω φ *ᵥ Pi.single k 1 =
      Complex.exp (Complex.I * (((k.val : ℝ) * ω + φ : ℝ) : ℂ)) • Pi.single k 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, diagPhaseUnitMat_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i
    (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik]

/-- Multiplicative composition law $V(\omega_1, \phi_1) V(\omega_2, \phi_2) =
V(\omega_1 + \omega_2, \phi_1 + \phi_2)$. -/
theorem diagPhaseUnitMat_mul (n : ℕ) (ω₁ φ₁ ω₂ φ₂ : ℝ) :
    diagPhaseUnitMat n ω₁ φ₁ * diagPhaseUnitMat n ω₂ φ₂ =
      diagPhaseUnitMat n (ω₁ + ω₂) (φ₁ + φ₂) := by
  ext i j
  simp only [Matrix.mul_apply, diagPhaseUnitMat_apply]
  rw [Finset.sum_eq_single i
    (fun k _ hk ↦ by simp [Ne.symm hk])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp [hij]

/-- Conjugate transpose identity $V(\omega, \phi)^\dagger = V(-\omega, -\phi)$ (`main.tex`
line 158). -/
@[simp]
theorem diagPhaseUnitMat_conjTranspose (n : ℕ) (ω φ : ℝ) :
    (diagPhaseUnitMat n ω φ)ᴴ = diagPhaseUnitMat n (-ω) (-φ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, diagPhaseUnitMat_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  · simp [hij, Ne.symm hij]

/-- Every diagonal phase operator $V(\omega, \phi)$ is unitary. -/
theorem diagPhaseUnitMat_mem_unitaryGroup (n : ℕ) (ω φ : ℝ) :
    diagPhaseUnitMat n ω φ ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagPhaseUnitMat_conjTranspose,
    diagPhaseUnitMat_mul, add_neg_cancel, add_neg_cancel]
  ext i j
  simp only [diagPhaseUnitMat_apply, Matrix.one_apply, mul_zero, add_zero, Complex.ofReal_zero,
    Complex.exp_zero]

/-- $2\pi$-periodicity of $C(\omega, \phi)$ in frequency $\omega$ (`main.tex` line 101). -/
theorem cosDiagMat_add_two_pi (n : ℕ) (ω φ : ℝ) :
    cosDiagMat n (ω + 2 * Real.pi) φ = cosDiagMat n ω φ := by
  ext i j
  simp only [cosDiagMat_apply]
  split_ifs with h
  · have harg :
        (i.val : ℝ) * (ω + 2 * Real.pi) + φ = ((i.val : ℝ) * ω + φ) + i.val * (2 * Real.pi) := by
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  · rfl

/-- $2\pi$-periodicity of $S(\omega, \phi)$ in frequency $\omega$ (`main.tex` line 101). -/
theorem sinDiagMat_add_two_pi (n : ℕ) (ω φ : ℝ) :
    sinDiagMat n (ω + 2 * Real.pi) φ = sinDiagMat n ω φ := by
  ext i j
  simp only [sinDiagMat_apply]
  split_ifs with h
  · have harg :
        (i.val : ℝ) * (ω + 2 * Real.pi) + φ = ((i.val : ℝ) * ω + φ) + i.val * (2 * Real.pi) := by
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  · rfl

/-- $2\pi$-periodicity of $V(\omega, \phi)$ in frequency $\omega$ (`main.tex` line 101). -/
theorem diagPhaseUnitMat_add_two_pi (n : ℕ) (ω φ : ℝ) :
    diagPhaseUnitMat n (ω + 2 * Real.pi) φ = diagPhaseUnitMat n ω φ := by
  rw [← cosDiagMatC_add_I_smul_sinDiagMatC, ← cosDiagMatC_add_I_smul_sinDiagMatC]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, cosDiagMatC_apply, sinDiagMatC_apply, smul_eq_mul]
  split_ifs with h
  · have harg :
        (i.val : ℝ) * (ω + 2 * Real.pi) + φ = ((i.val : ℝ) * ω + φ) + i.val * (2 * Real.pi) := by
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · rfl

/-! ### 2. Little-endian binary expansion, phase-gate product, and truncation bound -/

/-- Little-endian binary reconstruction $k = \sum_{q = 0}^{n - 1} k_q 2^q$ for $k < 2^n$
(`main.tex` lines 90, 115). -/
theorem sum_bitVal_two_pow : ∀ (n k : ℕ), k < 2 ^ n →
    (∑ q ∈ Finset.range n, bitVal k q * 2 ^ q) = k
  | 0, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | n + 1, k, hk => by
    rw [Finset.sum_range_succ']
    have hshift : ∀ q : ℕ, bitVal k (q + 1) * 2 ^ (q + 1) = (bitVal (k / 2) q * 2 ^ q) * 2 := by
      intro q
      simp only [bitVal_def, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    simp_rw [hshift, ← Finset.sum_mul]
    have hdiv : k / 2 < 2 ^ n := by
      rw [pow_succ'] at hk
      omega
    rw [sum_bitVal_two_pow n (k / 2) hdiv]
    simp only [bitVal_def, pow_zero, Nat.div_one, mul_one]
    omega

/-- Single-qubit phase gate $P(\theta)$ acting on wire $q \in \mathrm{Fin}\,n$ (little-endian)
of an $n$-qubit register (`eq:unitary_phase_V`, `fig:prodP`). -/
noncomputable def singleQubitPhaseOnWire (n : ℕ) (q : Fin n) (θ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun k : Fin (2 ^ n) ↦
    phaseGateMat θ ⟨bitVal k.val q.val, bitVal_lt_two k.val q.val⟩
      ⟨bitVal k.val q.val, bitVal_lt_two k.val q.val⟩

@[simp, grind =]
theorem singleQubitPhaseOnWire_apply (n : ℕ) (q : Fin n) (θ : ℝ) (k l : Fin (2 ^ n)) :
    singleQubitPhaseOnWire n q θ k l =
      if k = l then
        if bitVal k.val q.val = 1 then Complex.exp (Complex.I * (θ : ℂ)) else 1
      else 0 := by
  simp only [singleQubitPhaseOnWire, Matrix.diagonal_apply]
  split_ifs with hkl hb
  · have h1 : (⟨bitVal k.val q.val, bitVal_lt_two k.val q.val⟩ : Fin 2) = 1 := Fin.ext hb
    simp [h1]
  · have h0' : bitVal k.val q.val = 0 := by
      have := bitVal_lt_two k.val q.val
      omega
    have h0 : (⟨bitVal k.val q.val, bitVal_lt_two k.val q.val⟩ : Fin 2) = 0 := Fin.ext h0'
    simp [h0]
  · rfl

/-- Each wire phase gate `singleQubitPhaseOnWire n q θ` is unitary. -/
theorem singleQubitPhaseOnWire_mem_unitaryGroup (n : ℕ) (q : Fin n) (θ : ℝ) :
    singleQubitPhaseOnWire n q θ ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, singleQubitPhaseOnWire_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single k
    (fun m _ hm ↦ by simp [Ne.symm hm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  by_cases hkl : k = l
  · subst hkl
    split_ifs with hkk hb
    · simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
        Complex.conj_I, Complex.conj_ofReal]
      have hzero : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    · simp
    · exact absurd rfl hkk
  · simp [hkl, Ne.symm hkl]

/-- Product of a list of diagonal matrices is diagonal with pointwise-multiplied entries. -/
private theorem prod_list_diagonal {ι : Type*} [DecidableEq ι] [Fintype ι] :
    ∀ (l : List (ι → ℂ)),
      (l.map Matrix.diagonal).prod = Matrix.diagonal (fun i ↦ (l.map fun d ↦ d i).prod)
  | [] => by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  | d :: ds => by
    rw [List.map_cons, List.prod_cons, prod_list_diagonal ds]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, List.map_cons, List.prod_cons]
    rw [Finset.sum_eq_single i
      (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

/-- Phase-gate factorization (`eq:unitary_phase_V`, `fig:prodP`):
$V(\omega) = \prod_{q = 0}^{n - 1} P_q(2^q \omega)$. -/
theorem diagPhaseUnitMat_eq_prod_singleQubitPhase (n : ℕ) (ω : ℝ) :
    diagPhaseUnitMat n ω 0 =
      (List.ofFn fun q : Fin n ↦
        singleQubitPhaseOnWire n q (((2 ^ q.val : ℕ) : ℝ) * ω)).prod := by
  let d : Fin n → Fin (2 ^ n) → ℂ := fun q k ↦
    if bitVal k.val q.val = 1 then
      Complex.exp (Complex.I * ((((2 ^ q.val : ℕ) : ℝ) * ω : ℝ) : ℂ))
    else 1
  have hmap :
      (List.ofFn fun q : Fin n ↦
        singleQubitPhaseOnWire n q (((2 ^ q.val : ℕ) : ℝ) * ω)) =
      (List.ofFn d).map Matrix.diagonal := by
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    simp only [List.getElem_ofFn, Function.comp_apply]
    ext k l
    simp [d, singleQubitPhaseOnWire_apply, Matrix.diagonal_apply]
  rw [hmap, prod_list_diagonal]
  ext k l
  simp only [diagPhaseUnitMat_apply, Matrix.diagonal_apply, add_zero]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hbit : ∀ q : Fin n,
        d q k =
        Complex.exp (Complex.I * ((((bitVal k.val q.val * 2 ^ q.val : ℕ) : ℝ) * ω : ℝ) : ℂ)) := by
      intro q
      dsimp only [d]
      rcases eq_or_ne (bitVal k.val q.val) 0 with h0 | h1
      · simp [h0]
      · have h1' : bitVal k.val q.val = 1 := by
          have := bitVal_lt_two k.val q.val
          omega
        simp [h1']
    have hlist_prod :
        ((List.ofFn d).map fun f ↦ f k).prod =
          ∏ q : Fin n,
            Complex.exp
              (Complex.I * ((((bitVal k.val q.val * 2 ^ q.val : ℕ) : ℝ) * ω : ℝ) : ℂ)) := by
      rw [List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun q _ ↦ hbit q
    rw [hlist_prod, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    have hrange :
        (∑ q : Fin n, ((((bitVal k.val q.val * 2 ^ q.val : ℕ) : ℝ) * ω : ℝ) : ℂ)) =
          (((∑ q ∈ Finset.range n, bitVal k.val q * 2 ^ q : ℕ) : ℝ) : ℂ) * (ω : ℂ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      push_cast
      rw [Finset.sum_mul]
    rw [hrange, sum_bitVal_two_pow n k.val k.isLt]
    push_cast
    ring
  · simp [hkl]

/-- Recursive MSB-to-LSB tensor-product factorization (`fig:prodP`):
$V_{1 + n}(\omega) = P(2^n \omega) \otimes V_n(\omega)$. -/
theorem diagPhaseUnitMat_succ_eq_qubitKron (n : ℕ) (ω : ℝ) :
    diagPhaseUnitMat (1 + n) ω 0 =
      qubitKron (lift1Qubit (phaseGateMat (((2 ^ n : ℕ) : ℝ) * ω)))
        (diagPhaseUnitMat n ω 0) := by
  ext p q
  obtain ⟨⟨a, i⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective p
  obtain ⟨⟨b, j⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective q
  have hval : ∀ (c : Fin (2 ^ 1)) (k : Fin (2 ^ n)),
      ((qubitSplitEquiv 1 n).symm (c, k) : ℕ) = k.val + 2 ^ n * c.val := fun c k ↦ by
    have hdef : qubitSplitEquiv 1 n = (finCongr (pow_add 2 1 n)).trans finProdFinEquiv.symm := rfl
    rw [hdef]; simp [finProdFinEquiv]
  rw [qubitKron_apply_symm, diagPhaseUnitMat_apply, diagPhaseUnitMat_apply, hval a i]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, add_zero]
  fin_cases a <;> fin_cases b <;> simp
  split_ifs with hij
  · simp only [← Complex.exp_add]; congr 1; ring
  · simp

/-- Truncated diagonal phase operator dropping the $r$ least-significant single-qubit phase
gates $P_q(2^q \omega)$ for $q < r$ (`main.tex` line 127). -/
noncomputable def diagPhaseUnitMatTrunc (n r : ℕ) (ω : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (List.ofFn fun q : Fin n ↦
    if r ≤ q.val then singleQubitPhaseOnWire n q (((2 ^ q.val : ℕ) : ℝ) * ω) else 1).prod

private theorem sum_bitVal_high_two_pow (n r k : ℕ) (hrn : r ≤ n) (hk : k < 2 ^ n) :
    (∑ q ∈ Finset.range n, (if r ≤ q then bitVal k q * 2 ^ q else 0)) =
      (k / 2 ^ r) * 2 ^ r := by
  have hsplit :
      (∑ q ∈ Finset.range n, (if r ≤ q then bitVal k q * 2 ^ q else 0)) +
        ∑ q ∈ Finset.range r, bitVal k q * 2 ^ q = k := by
    have hsub : Finset.range r ⊆ Finset.range n := Finset.range_mono hrn
    have hsum_all :
        (∑ q ∈ Finset.range n, bitVal k q * 2 ^ q) = k := sum_bitVal_two_pow n k hk
    rw [← Finset.sum_sdiff hsub] at hsum_all
    have hsdiff :
        (∑ q ∈ Finset.range n \ Finset.range r, bitVal k q * 2 ^ q) =
          ∑ q ∈ Finset.range n, (if r ≤ q then bitVal k q * 2 ^ q else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter]
      omega
    linarith
  have hlow : (∑ q ∈ Finset.range r, bitVal k q * 2 ^ q) = k % 2 ^ r := by
    have hbit_mod : ∀ q : ℕ, q < r → bitVal k q = bitVal (k % 2 ^ r) q := by
      intro q hqr
      simp only [bitVal_def]
      obtain ⟨m, rfl⟩ : ∃ m, r = q + (m + 1) := ⟨r - q - 1, by omega⟩
      rw [pow_add, mul_comm (2 ^ q), Nat.mod_mul_left_div_self, pow_succ',
        Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 ^ m))]
    calc
      (∑ q ∈ Finset.range r, bitVal k q * 2 ^ q)
        = ∑ q ∈ Finset.range r, bitVal (k % 2 ^ r) q * 2 ^ q := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [hbit_mod q (Finset.mem_range.mp hq)]
      _ = k % 2 ^ r := sum_bitVal_two_pow r (k % 2 ^ r) (Nat.mod_lt k (Nat.two_pow_pos r))
  rw [hlow] at hsplit
  have hdiv : k % 2 ^ r + (k / 2 ^ r) * 2 ^ r = k := by
    rw [mul_comm]
    exact Nat.mod_add_div k (2 ^ r)
  omega

/-- Entrywise diagonal formula for `diagPhaseUnitMatTrunc n r ω` when $r \le n$:
`diagPhaseUnitMatTrunc n r ω =
  Matrix.diagonal (fun k ↦ exp (I * ((k / 2^r * 2^r : ℕ) : ℝ) * ω))`. -/
theorem diagPhaseUnitMatTrunc_eq_diagonal (n r : ℕ) (ω : ℝ) (hrn : r ≤ n) :
    diagPhaseUnitMatTrunc n r ω =
      Matrix.diagonal fun k : Fin (2 ^ n) ↦
        Complex.exp (Complex.I * ((((k.val / 2 ^ r * 2 ^ r : ℕ) : ℝ) * ω : ℝ) : ℂ)) := by
  let d : Fin n → Fin (2 ^ n) → ℂ := fun q k ↦
    if r ≤ q.val then
      if bitVal k.val q.val = 1 then
        Complex.exp (Complex.I * ((((2 ^ q.val : ℕ) : ℝ) * ω : ℝ) : ℂ))
      else 1
    else 1
  have hmap :
      (List.ofFn fun q : Fin n ↦
        if r ≤ q.val then singleQubitPhaseOnWire n q (((2 ^ q.val : ℕ) : ℝ) * ω) else 1) =
      (List.ofFn d).map Matrix.diagonal := by
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    simp only [List.getElem_ofFn, Function.comp_apply]
    ext k l
    split_ifs with hr
    · simp [d, hr, singleQubitPhaseOnWire_apply, Matrix.diagonal_apply]
    · simp [d, hr, Matrix.one_apply, Matrix.diagonal_apply]
  rw [diagPhaseUnitMatTrunc, hmap, prod_list_diagonal]
  ext k l
  simp only [Matrix.diagonal_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hbit : ∀ q : Fin n,
        d q k =
          Complex.exp
            (Complex.I *
              ((((if r ≤ q.val then bitVal k.val q.val * 2 ^ q.val else 0 : ℕ) : ℝ) * ω : ℝ) :
                ℂ)) := by
      intro q
      dsimp only [d]
      split_ifs with hr hb
      · simp [hb]
      · have h0 : bitVal k.val q.val = 0 := by
          have := bitVal_lt_two k.val q.val
          omega
        simp [h0]
      · simp
    have hlist_prod :
        ((List.ofFn d).map fun f ↦ f k).prod =
          ∏ q : Fin n,
            Complex.exp
              (Complex.I *
                ((((if r ≤ q.val then bitVal k.val q.val * 2 ^ q.val else 0 : ℕ) : ℝ) * ω :
                  ℝ) : ℂ)) := by
      rw [List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun q _ ↦ hbit q
    rw [hlist_prod, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    have hrange :
        (∑ q : Fin n,
          ((((if r ≤ q.val then bitVal k.val q.val * 2 ^ q.val else 0 : ℕ) : ℝ) * ω : ℝ) : ℂ)) =
          (((∑ q ∈ Finset.range n,
            (if r ≤ q then bitVal k.val q * 2 ^ q else 0) : ℕ) : ℝ) : ℂ) * (ω : ℂ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      push_cast
      rw [Finset.sum_mul]
    rw [hrange, sum_bitVal_high_two_pow n r k.val hrn k.isLt]
    push_cast
    ring
  · simp [hkl]

private theorem norm_exp_I_sub_exp_I_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  have hfac :
      Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
        Complex.exp (Complex.I * (θ₂ : ℂ)) *
          (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [hfac, norm_mul, mul_comm Complex.I (θ₂ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  have htrig :
      Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1 =
        ((Real.cos (θ₁ - θ₂) - 1 : ℝ) : ℂ) +
          (Real.sin (θ₁ - θ₂) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I ((θ₁ - θ₂ : ℝ) : ℂ), Complex.exp_mul_I]
    push_cast
    ring
  have hsq :
      ‖Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1‖ ^ 2 =
        4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    rw [htrig, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add]
    have hcos : Real.cos (θ₁ - θ₂) - 1 = -2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      have hsin2 := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      have harg : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
      rw [harg] at h2
      linarith
    have hsin : Real.sin (θ₁ - θ₂) =
        2 * Real.sin ((θ₁ - θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2) := by
      have h2 := Real.sin_two_mul ((θ₁ - θ₂) / 2)
      have harg : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
      rw [harg] at h2
      exact h2
    rw [hcos, hsin]
    have hsc := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
    calc
      (-2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2) * (-2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2) +
          (2 * Real.sin ((θ₁ - θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2)) *
            (2 * Real.sin ((θ₁ - θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2))
        = 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 *
            (Real.sin ((θ₁ - θ₂) / 2) ^ 2 + Real.cos ((θ₁ - θ₂) / 2) ^ 2) := by ring
      _ = 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by rw [hsc, mul_one]
  have hsin_le : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
  have hsq_le : 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ |θ₁ - θ₂| ^ 2 := by
    have h1 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin ((θ₁ - θ₂) / 2)), ← sq_abs ((θ₁ - θ₂) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    rw [sq_abs]
    linarith
  have hnorm_sq : ‖Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1‖ ^ 2 ≤ |θ₁ - θ₂| ^ 2 := by
    linarith [hsq, hsq_le]
  exact le_of_sq_le_sq hnorm_sq (abs_nonneg _)

/-- Entrywise phase truncation error bound (`main.tex` line 127): for `r ≤ n` and `0 ≤ ω`,
every diagonal entry difference between `diagPhaseUnitMat n ω 0` and
`diagPhaseUnitMatTrunc n r ω` has norm at most `(2 ^ r - 1) * ω`. -/
theorem norm_diagPhaseUnitMat_sub_trunc_apply_le (n r : ℕ) (ω : ℝ) (hrn : r ≤ n) (hω : 0 ≤ ω)
    (k : Fin (2 ^ n)) :
    ‖(diagPhaseUnitMat n ω 0 - diagPhaseUnitMatTrunc n r ω) k k‖ ≤
      ((2 ^ r - 1 : ℕ) : ℝ) * ω := by
  rw [Matrix.sub_apply, diagPhaseUnitMat_eq_diagonal_aux,
    diagPhaseUnitMatTrunc_eq_diagonal n r ω hrn]
  simp only [Matrix.diagonal_apply, ↓reduceIte]
  refine (norm_exp_I_sub_exp_I_le ((k.val : ℝ) * ω)
    (((k.val / 2 ^ r * 2 ^ r : ℕ) : ℝ) * ω)).trans ?_
  have hrem_le : k.val - k.val / 2 ^ r * 2 ^ r ≤ 2 ^ r - 1 := by
    have hmod : k.val % 2 ^ r < 2 ^ r := Nat.mod_lt k.val (Nat.two_pow_pos r)
    have hdiv : k.val % 2 ^ r + k.val / 2 ^ r * 2 ^ r = k.val := by
      rw [mul_comm]
      exact Nat.mod_add_div k.val (2 ^ r)
    omega
  have hle_nat : k.val / 2 ^ r * 2 ^ r ≤ k.val :=
    Nat.div_mul_le_self k.val (2 ^ r)
  have hdiff_nonneg : 0 ≤ (k.val : ℝ) * ω - ((k.val / 2 ^ r * 2 ^ r : ℕ) : ℝ) * ω := by
    rw [← sub_mul]
    have hcast : ((k.val / 2 ^ r * 2 ^ r : ℕ) : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hle_nat
    exact mul_nonneg (sub_nonneg.mpr hcast) hω
  rw [abs_of_nonneg hdiff_nonneg, ← sub_mul, ← Nat.cast_sub hle_nat]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrem_le) hω
where
  diagPhaseUnitMat_eq_diagonal_aux (n : ℕ) (ω : ℝ) :
      diagPhaseUnitMat n ω 0 =
        Matrix.diagonal fun k : Fin (2 ^ n) ↦
          Complex.exp (Complex.I * (((k.val : ℝ) * ω : ℝ) : ℂ)) := by
    ext i j
    simp [diagPhaseUnitMat_apply, Matrix.diagonal_apply]

/-- Operator-norm bound for small-frequency phase-gate truncation (`main.tex` line 127):
for `r ≤ n` and `0 ≤ ω`,
`‖diagPhaseUnitMat n ω 0 - diagPhaseUnitMatTrunc n r ω‖ ≤ ((2 ^ r - 1 : ℕ) : ℝ) * ω`. -/
theorem l2_opNorm_diagPhaseUnitMat_sub_trunc (n r : ℕ) (ω : ℝ) (hrn : r ≤ n) (hω : 0 ≤ ω) :
    ‖diagPhaseUnitMat n ω 0 - diagPhaseUnitMatTrunc n r ω‖ ≤
      ((2 ^ r - 1 : ℕ) : ℝ) * ω := by
  have hdiag :
      diagPhaseUnitMat n ω 0 - diagPhaseUnitMatTrunc n r ω =
        Matrix.diagonal fun k : Fin (2 ^ n) ↦
          Complex.exp (Complex.I * (((k.val : ℝ) * ω : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((((k.val / 2 ^ r * 2 ^ r : ℕ) : ℝ) * ω : ℝ) : ℂ)) := by
    rw [diagPhaseUnitMatTrunc_eq_diagonal n r ω hrn]
    ext i j
    simp only [Matrix.sub_apply, diagPhaseUnitMat_apply, Matrix.diagonal_apply, add_zero]
    split_ifs <;> simp
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  have hbound : 0 ≤ ((2 ^ r - 1 : ℕ) : ℝ) * ω := by positivity
  refine (pi_norm_le_iff_of_nonneg (x := fun k : Fin (2 ^ n) ↦
    Complex.exp (Complex.I * (((k.val : ℝ) * ω : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((((k.val / 2 ^ r * 2 ^ r : ℕ) : ℝ) * ω : ℝ) : ℂ)))
    hbound).mpr fun k ↦ ?_
  have hk := norm_diagPhaseUnitMat_sub_trunc_apply_le n r ω hrn hω k
  simpa [Matrix.sub_apply, diagPhaseUnitMat_apply, diagPhaseUnitMatTrunc_eq_diagonal n r ω hrn]
    using hk

/-- Small-frequency phase-gate truncation bound (`main.tex` line 127): when
$0 \le \omega \le 2\pi / 2^n$ and $k \le n$ leading qubits are retained (dropping $r = n - k$
trailing phase gates) with $2\pi / 2^k \le \varepsilon$, the operator-norm error satisfies
$\|V(\omega) - V_{\mathrm{trunc}}(n, n - k, \omega)\| \le \varepsilon$. -/
theorem l2_opNorm_diagPhaseUnitMat_sub_trunc_of_small_freq (n k : ℕ) (ω ε : ℝ)
    (hkn : k ≤ n) (hω0 : 0 ≤ ω) (hω_le : ω ≤ 2 * Real.pi / (2 ^ n : ℝ))
    (hε : 2 * Real.pi / (2 ^ k : ℝ) ≤ ε) :
    ‖diagPhaseUnitMat n ω 0 - diagPhaseUnitMatTrunc n (n - k) ω‖ ≤ ε := by
  have h1 := l2_opNorm_diagPhaseUnitMat_sub_trunc n (n - k) ω (Nat.sub_le n k) hω0
  have h2 : ((2 ^ (n - k) - 1 : ℕ) : ℝ) * ω ≤
      (2 ^ (n - k) : ℝ) * (2 * Real.pi / (2 ^ n : ℝ)) := by
    refine mul_le_mul ?_ hω_le hω0 (by positivity)
    have hpow1 : 1 ≤ 2 ^ (n - k) := Nat.one_le_two_pow
    rw [Nat.cast_sub hpow1]
    norm_num
  have h3 : (2 ^ (n - k) : ℝ) * (2 * Real.pi / (2 ^ n : ℝ)) = 2 * Real.pi / (2 ^ k : ℝ) := by
    have hpow : (2 ^ n : ℝ) = (2 ^ (n - k) : ℝ) * (2 ^ k : ℝ) := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have h2nk : (2 ^ (n - k) : ℝ) ≠ 0 := by positivity
    have h2k : (2 ^ k : ℝ) ≠ 0 := by positivity
    rw [hpow]
    field_simp
  linarith

/-- Logarithmic-qubit phase truncation error bound (`main.tex` line 127): for
$0 \le \omega \le 2\pi / 2^n$ and $\varepsilon > 0$, some $k \le n$ with
$2^k \le \max(1, 4\pi / \varepsilon)$ satisfies
$\|V(\omega) - V_{\mathrm{trunc}}(n, n - k, \omega)\| \le \varepsilon$. -/
theorem exists_diagPhaseUnitMatTrunc_error_le (n : ℕ) (ω ε : ℝ)
    (hω0 : 0 ≤ ω) (hω_le : ω ≤ 2 * Real.pi / (2 ^ n : ℝ)) (hε : 0 < ε) :
    ∃ k ≤ n, (2 ^ k : ℝ) ≤ max 1 (4 * Real.pi / ε) ∧
      ‖diagPhaseUnitMat n ω 0 - diagPhaseUnitMatTrunc n (n - k) ω‖ ≤ ε := by
  let x : ℝ := 2 * Real.pi / ε
  let c : ℕ := Nat.clog 2 (Nat.ceil x)
  refine ⟨min n c, Nat.min_le_left n c, ?_, ?_⟩
  · have hmin_le : (2 ^ min n c : ℝ) ≤ (2 ^ c : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.min_le_right n c)
    refine le_trans hmin_le ?_
    by_cases hx1 : x ≤ 1
    · have hm1 : Nat.ceil x ≤ 1 := Nat.ceil_le.mpr (by simpa using hx1)
      have hc0 : c = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h | h <;> simp [c, h]
      simp [hc0]
    · have hm_gt : 1 < Nat.ceil x := by
        by_contra h
        exact hx1 (le_trans (Nat.le_ceil x) (by exact_mod_cast not_lt.mp h))
      have hc_pos : 0 < c := Nat.clog_pos (by decide) hm_gt
      have hpow_lt : 2 ^ (c - 1) < Nat.ceil x :=
        (Nat.lt_clog_iff_pow_lt (by decide)).mp (Nat.pred_lt hc_pos.ne')
      have hpred : ((2 ^ (c - 1) : ℕ) : ℝ) < x := by
        have h1 : ((2 ^ (c - 1) : ℕ) : ℝ) + 1 ≤ (Nat.ceil x : ℝ) := by exact_mod_cast hpow_lt
        linarith [Nat.ceil_lt_add_one (show 0 ≤ x by positivity)]
      have h2c : (2 ^ c : ℝ) = 2 * ((2 ^ (c - 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ c = 2 * 2 ^ (c - 1) by rw [← pow_succ', Nat.sub_add_cancel hc_pos])
      have h4pi : 4 * Real.pi / ε = 2 * x := by simp [x]; ring
      exact le_trans (by linarith) (le_max_right 1 (4 * Real.pi / ε))
  · rcases le_total n c with hnc | hcn
    · rw [min_eq_left hnc, Nat.sub_self]
      have h0 := l2_opNorm_diagPhaseUnitMat_sub_trunc n 0 ω (Nat.zero_le n) hω0
      have hzero : (((2 ^ 0 - 1 : ℕ) : ℝ) * ω) = 0 := by simp
      linarith
    · rw [min_eq_right hcn]
      refine l2_opNorm_diagPhaseUnitMat_sub_trunc_of_small_freq n c ω ε hcn hω0 hω_le ?_
      have hx_le : x ≤ (2 ^ c : ℝ) :=
        (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog (by decide) (Nat.ceil x))
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_le_iff₀ hε).mp hx_le]

/-! ### 3. Theorem 1: Block encoding circuit for `C(ω, φ)` and `S(ω, φ)` (`thm:be`) -/

/-- Lifting a $2 \times 2$ unitary matrix onto `Fin (2 ^ 1)` preserves unitarity. -/
theorem lift1Qubit_mem_unitaryGroup' {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : G ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    lift1Qubit G ∈ Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ :=
  lift1Qubit_mem_unitaryGroup hG

/-- The $(n + 1)$-qubit unitary circuit $U_{C(\omega, \phi)}$ (`eq:UA_general`, `fig:circuit`):
$U_{C(\omega, \phi)} = (H \otimes I)(I \otimes V(\omega, \phi)^\dagger)
(|0\rangle\langle 0| \otimes V(2\omega, 2\phi) + |1\rangle\langle 1| \otimes I)(H \otimes I)$. -/
noncomputable def cosBlockEncodingCircuit (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ :=
  qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
    qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n (-ω) (-φ)) *
    ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1 *
    qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

/-- Circuit form of $U_{C(\omega, \phi)}$ (`eq:UA_general`, `fig:circuit`) with explicit
$V(\omega, \phi)^\dagger$. -/
theorem cosBlockEncodingCircuit_eq_UA_general (n : ℕ) (ω φ : ℝ) :
    cosBlockEncodingCircuit n ω φ =
      qubitKron (lift1Qubit hadamardMat) 1 *
        qubitKron 1 (diagPhaseUnitMat n ω φ)ᴴ *
        ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1 *
        qubitKron (lift1Qubit hadamardMat) 1 := by
  rw [cosBlockEncodingCircuit, diagPhaseUnitMat_conjTranspose]

/-- Unitarity of `cosBlockEncodingCircuit n ω φ` (`thm:be`). -/
theorem cosBlockEncodingCircuit_mem_unitaryGroup (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    cosBlockEncodingCircuit n ω φ ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  have hH : qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ :=
    qubitKron_mem_unitaryGroup (lift1Qubit_mem_unitaryGroup hadamardMat_mem_unitaryGroup)
      (Submonoid.one_mem _)
  have hV1 : qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
      (diagPhaseUnitMat n (-ω) (-φ)) ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ :=
    qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (diagPhaseUnitMat_mem_unitaryGroup n (-ω) (-φ))
  have hC : ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1 ∈
      Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ :=
    ctrl0Gate_mem_unitaryGroup (diagPhaseUnitMat_mem_unitaryGroup n (2 * ω) (2 * φ))
      (Submonoid.one_mem _)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hH hV1) hC) hH

/-- Helper computing the middle controlled-phase product
$(I \otimes V(-\omega, -\phi)) \cdot \mathrm{ctrl}_0(V(2\omega, 2\phi), I)$. -/
private theorem midLayer_apply (n : ℕ) (ω φ : ℝ) (a b : Fin (2 ^ 1)) (i j : Fin (2 ^ n)) :
    (qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n (-ω) (-φ)) *
      ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1)
      ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm (b, j)) =
    if a = b then
      (if a = 0 then diagPhaseUnitMat n ω φ i j else diagPhaseUnitMat n (-ω) (-φ) i j)
    else 0 := by
  rw [Matrix.mul_apply]
  have hsum :
      (∑ k : Fin (2 ^ (1 + n)),
        qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n (-ω) (-φ))
          ((qubitSplitEquiv 1 n).symm (a, i)) k *
        ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1 k
          ((qubitSplitEquiv 1 n).symm (b, j))) =
      ∑ r : Fin (2 ^ 1) × Fin (2 ^ n),
        qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n (-ω) (-φ))
          ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm r) *
        ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1 ((qubitSplitEquiv 1 n).symm r)
          ((qubitSplitEquiv 1 n).symm (b, j)) :=
    (Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm
  rw [hsum, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single a (fun c hc ↦ Finset.sum_eq_zero fun l _ ↦ by
    rw [qubitKron_apply_symm]
    simp [hc.symm])]
  simp only [qubitKron_apply_symm, Matrix.one_apply_eq, one_mul]
  have hmul :
      (∑ l : Fin (2 ^ n),
        diagPhaseUnitMat n (-ω) (-φ) i l *
          ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1 ((qubitSplitEquiv 1 n).symm (a, l))
            ((qubitSplitEquiv 1 n).symm (b, j))) =
      (diagPhaseUnitMat n (-ω) (-φ) *
        Matrix.of fun l m ↦ ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1
          ((qubitSplitEquiv 1 n).symm (a, l)) ((qubitSplitEquiv 1 n).symm (b, m))) i j := rfl
  rw [hmul]
  rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩
  · have hblk : (Matrix.of fun l m ↦ ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1
        ((qubitSplitEquiv 1 n).symm (⟨0, ha⟩, l)) ((qubitSplitEquiv 1 n).symm (⟨0, hb⟩, m))) =
        diagPhaseUnitMat n (2 * ω) (2 * φ) := by
      ext l m
      exact ctrl0Gate_apply_zero_zero _ _ l m
    change (diagPhaseUnitMat n (-ω) (-φ) *
      Matrix.of fun l m ↦ ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1
        ((qubitSplitEquiv 1 n).symm (⟨0, ha⟩, l)) ((qubitSplitEquiv 1 n).symm (⟨0, hb⟩, m))) i j =
      if (0 : Fin (2 ^ 1)) = 0 then
        (if (0 : Fin (2 ^ 1)) = 0 then diagPhaseUnitMat n ω φ i j
         else diagPhaseUnitMat n (-ω) (-φ) i j)
      else 0
    rw [hblk, diagPhaseUnitMat_mul]
    have hw : -ω + 2 * ω = ω := by ring
    have hp : -φ + 2 * φ = φ := by ring
    rw [hw, hp]
    simp
  · have hblk :
        (Matrix.of fun l m ↦ ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1
          ((qubitSplitEquiv 1 n).symm (⟨0, ha⟩, l))
          ((qubitSplitEquiv 1 n).symm (⟨1, hb⟩, m))) = 0 := by
      ext l m
      exact ctrl0Gate_apply_zero_one _ _ l m
    change (diagPhaseUnitMat n (-ω) (-φ) *
      Matrix.of fun l m ↦ ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1
        ((qubitSplitEquiv 1 n).symm (⟨0, ha⟩, l)) ((qubitSplitEquiv 1 n).symm (⟨1, hb⟩, m))) i j =
      if (0 : Fin (2 ^ 1)) = 1 then
        (if (0 : Fin (2 ^ 1)) = 0 then diagPhaseUnitMat n ω φ i j
         else diagPhaseUnitMat n (-ω) (-φ) i j)
      else 0
    rw [hblk, Matrix.mul_zero]
    simp
  · omega
  · have hblk :
        (Matrix.of fun l m ↦ ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1
          ((qubitSplitEquiv 1 n).symm (⟨1, ha⟩, l))
          ((qubitSplitEquiv 1 n).symm (⟨0, hb⟩, m))) = 0 := by
      ext l m
      exact ctrl0Gate_apply_one_zero _ _ l m
    change (diagPhaseUnitMat n (-ω) (-φ) *
      Matrix.of fun l m ↦ ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1
        ((qubitSplitEquiv 1 n).symm (⟨1, ha⟩, l)) ((qubitSplitEquiv 1 n).symm (⟨0, hb⟩, m))) i j =
      if (1 : Fin (2 ^ 1)) = 0 then
        (if (1 : Fin (2 ^ 1)) = 0 then diagPhaseUnitMat n ω φ i j
         else diagPhaseUnitMat n (-ω) (-φ) i j)
      else 0
    rw [hblk, Matrix.mul_zero]
    simp
  · have hblk :
        (Matrix.of fun l m ↦ ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1
          ((qubitSplitEquiv 1 n).symm (⟨1, ha⟩, l))
          ((qubitSplitEquiv 1 n).symm (⟨1, hb⟩, m))) = 1 := by
      ext l m
      exact ctrl0Gate_apply_one_one _ _ l m
    change (diagPhaseUnitMat n (-ω) (-φ) *
      Matrix.of fun l m ↦ ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1
        ((qubitSplitEquiv 1 n).symm (⟨1, ha⟩, l)) ((qubitSplitEquiv 1 n).symm (⟨1, hb⟩, m))) i j =
      if (1 : Fin (2 ^ 1)) = 1 then
        (if (1 : Fin (2 ^ 1)) = 0 then diagPhaseUnitMat n ω φ i j
         else diagPhaseUnitMat n (-ω) (-φ) i j)
      else 0
    rw [hblk, Matrix.mul_one]
    simp
  · omega
  · omega
  · omega
  · omega

/-- Sandwiching a diagonal-in-ancilla operator `ctrl0Gate D₀ D₁` by $H \otimes I$ on both sides
produces $\frac{1}{2}(D_0 + D_1)$ on the diagonal blocks and $\frac{1}{2}(D_0 - D_1)$ on the
off-diagonal blocks. -/
theorem hadamard_sandwich_block (n : ℕ)
    (M : Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ)
    (D₀ D₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hM : ∀ (a b : Fin (2 ^ 1)) (i j : Fin (2 ^ n)),
      M ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm (b, j)) =
        if a = b then (if a = 0 then D₀ i j else D₁ i j) else 0)
    (a b : Fin (2 ^ 1)) (i j : Fin (2 ^ n)) :
    (qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
      M *
      qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
      ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm (b, j)) =
    if a = b then ((1 / 2 : ℝ) : ℂ) * (D₀ i j + D₁ i j)
    else ((1 / 2 : ℝ) : ℂ) * (D₀ i j - D₁ i j) := by
  have hsum2 : ∀ f : Fin (2 ^ 1) → ℂ, (∑ x : Fin (2 ^ 1), f x) = f 0 + f 1 := by
    intro f
    rw [← Equiv.sum_comp (finCongr (pow_one 2)).symm f, Fin.sum_univ_two]
    rfl
  rw [Matrix.mul_apply]
  have h1 :
      (∑ k : Fin (2 ^ (1 + n)),
        (qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * M)
          ((qubitSplitEquiv 1 n).symm (a, i)) k *
        qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) k
          ((qubitSplitEquiv 1 n).symm (b, j))) =
      ∑ r : Fin (2 ^ 1) × Fin (2 ^ n),
        (qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * M)
          ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm r) *
        qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          ((qubitSplitEquiv 1 n).symm r) ((qubitSplitEquiv 1 n).symm (b, j)) :=
    (Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm
  rw [h1, Fintype.sum_prod_type]
  have hright : ∀ c : Fin (2 ^ 1),
      (∑ l : Fin (2 ^ n),
        (qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * M)
          ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm (c, l)) *
        qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          ((qubitSplitEquiv 1 n).symm (c, l)) ((qubitSplitEquiv 1 n).symm (b, j))) =
      (qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * M)
        ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm (c, j)) *
      lift1Qubit hadamardMat c b := by
    intro c
    rw [Finset.sum_eq_single j
      (fun l _ hl ↦ by
        rw [qubitKron_apply_symm]
        simp [hl])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    rw [qubitKron_apply_symm]
    simp
  simp_rw [hright, hsum2]
  have hleft : ∀ c : Fin (2 ^ 1),
      (qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * M)
        ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm (c, j)) =
      lift1Qubit hadamardMat a c * (if c = 0 then D₀ i j else D₁ i j) := by
    intro c
    rw [Matrix.mul_apply]
    have h2 :
        (∑ k : Fin (2 ^ (1 + n)),
          qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
            ((qubitSplitEquiv 1 n).symm (a, i)) k *
          M k ((qubitSplitEquiv 1 n).symm (c, j))) =
        ∑ r : Fin (2 ^ 1) × Fin (2 ^ n),
          qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
            ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm r) *
          M ((qubitSplitEquiv 1 n).symm r) ((qubitSplitEquiv 1 n).symm (c, j)) :=
      (Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm
    rw [h2, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single c (fun d hd ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [hM d c l j]
      simp [hd])]
    rw [Finset.sum_eq_single i
      (fun l _ hl ↦ by
        rw [qubitKron_apply_symm]
        simp [hl.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [qubitKron_apply_symm]
    simp [hM c c i j]
  rw [hleft 0, hleft 1]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hh00 : lift1Qubit hadamardMat 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [lift1Qubit_apply_zero_zero, hadamardMat_def, QuantumInformation.hadamardMat_apply]
    simp [Complex.ofReal_inv]
  have hh01 : lift1Qubit hadamardMat 0 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [lift1Qubit_apply_zero_one, hadamardMat_def, QuantumInformation.hadamardMat_apply]
    simp [Complex.ofReal_inv]
  have hh10 : lift1Qubit hadamardMat 1 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [lift1Qubit_apply_one_zero, hadamardMat_def, QuantumInformation.hadamardMat_apply]
    simp [Complex.ofReal_inv]
  have hh11 : lift1Qubit hadamardMat 1 1 = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [lift1Qubit_apply_one_one, hadamardMat_def, QuantumInformation.hadamardMat_apply]
    simp [Complex.ofReal_inv]
  rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩
  · change lift1Qubit hadamardMat 0 0 * (if (0 : Fin (2 ^ 1)) = 0 then D₀ i j else D₁ i j) *
        lift1Qubit hadamardMat 0 0 +
      lift1Qubit hadamardMat 0 1 * (if (1 : Fin (2 ^ 1)) = 0 then D₀ i j else D₁ i j) *
        lift1Qubit hadamardMat 1 0 =
      if (0 : Fin (2 ^ 1)) = 0 then ((1 / 2 : ℝ) : ℂ) * (D₀ i j + D₁ i j)
      else ((1 / 2 : ℝ) : ℂ) * (D₀ i j - D₁ i j)
    rw [hh00, hh01, hh10]
    simp only [↓reduceIte, one_ne_zero]
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * D₀ i j * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * D₁ i j * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (D₀ i j + D₁ i j) := by
          ring
      _ = ((1 / 2 : ℝ) : ℂ) * (D₀ i j + D₁ i j) := by rw [hsq]
  · change lift1Qubit hadamardMat 0 0 * (if (0 : Fin (2 ^ 1)) = 0 then D₀ i j else D₁ i j) *
        lift1Qubit hadamardMat 0 1 +
      lift1Qubit hadamardMat 0 1 * (if (1 : Fin (2 ^ 1)) = 0 then D₀ i j else D₁ i j) *
        lift1Qubit hadamardMat 1 1 =
      if (0 : Fin (2 ^ 1)) = 1 then ((1 / 2 : ℝ) : ℂ) * (D₀ i j + D₁ i j)
      else ((1 / 2 : ℝ) : ℂ) * (D₀ i j - D₁ i j)
    rw [hh00, hh01, hh11]
    simp only [↓reduceIte, one_ne_zero, zero_ne_one]
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * D₀ i j * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * D₁ i j * -((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (D₀ i j - D₁ i j) := by
          ring
      _ = ((1 / 2 : ℝ) : ℂ) * (D₀ i j - D₁ i j) := by rw [hsq]
  · omega
  · change lift1Qubit hadamardMat 1 0 * (if (0 : Fin (2 ^ 1)) = 0 then D₀ i j else D₁ i j) *
        lift1Qubit hadamardMat 0 0 +
      lift1Qubit hadamardMat 1 1 * (if (1 : Fin (2 ^ 1)) = 0 then D₀ i j else D₁ i j) *
        lift1Qubit hadamardMat 1 0 =
      if (1 : Fin (2 ^ 1)) = 0 then ((1 / 2 : ℝ) : ℂ) * (D₀ i j + D₁ i j)
      else ((1 / 2 : ℝ) : ℂ) * (D₀ i j - D₁ i j)
    rw [hh10, hh00, hh11]
    simp only [↓reduceIte, one_ne_zero]
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * D₀ i j * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
          -((1 / Real.sqrt 2 : ℝ) : ℂ) * D₁ i j * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (D₀ i j - D₁ i j) := by
          ring
      _ = ((1 / 2 : ℝ) : ℂ) * (D₀ i j - D₁ i j) := by rw [hsq]
  · change lift1Qubit hadamardMat 1 0 * (if (0 : Fin (2 ^ 1)) = 0 then D₀ i j else D₁ i j) *
        lift1Qubit hadamardMat 0 1 +
      lift1Qubit hadamardMat 1 1 * (if (1 : Fin (2 ^ 1)) = 0 then D₀ i j else D₁ i j) *
        lift1Qubit hadamardMat 1 1 =
      if (1 : Fin (2 ^ 1)) = 1 then ((1 / 2 : ℝ) : ℂ) * (D₀ i j + D₁ i j)
      else ((1 / 2 : ℝ) : ℂ) * (D₀ i j - D₁ i j)
    rw [hh10, hh01, hh11]
    simp only [↓reduceIte, one_ne_zero]
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * D₀ i j * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
          -((1 / Real.sqrt 2 : ℝ) : ℂ) * D₁ i j * -((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (D₀ i j + D₁ i j) := by
          ring
      _ = ((1 / 2 : ℝ) : ℂ) * (D₀ i j + D₁ i j) := by rw [hsq]
  · omega
  · omega
  · omega
  · omega

/-- Block structure of $U_{C(\omega, \phi)}$ (`fig:circuit`):
diagonal blocks equal $C(\omega, \phi)$ and off-diagonal blocks equal
$\mathrm{i} S(\omega, \phi)$. -/
theorem cosBlockEncodingCircuit_apply_symm (n : ℕ) (ω φ : ℝ)
    (a b : Fin (2 ^ 1)) (i j : Fin (2 ^ n)) :
    cosBlockEncodingCircuit n ω φ ((qubitSplitEquiv 1 n).symm (a, i))
      ((qubitSplitEquiv 1 n).symm (b, j)) =
    if a = b then cosDiagMatC n ω φ i j else Complex.I * sinDiagMatC n ω φ i j := by
  have hass :
      cosBlockEncodingCircuit n ω φ =
        qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
          (qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n (-ω) (-φ)) *
            ctrl0Gate (diagPhaseUnitMat n (2 * ω) (2 * φ)) 1) *
          qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    simp only [cosBlockEncodingCircuit, Matrix.mul_assoc]
  rw [hass, hadamard_sandwich_block n _ (diagPhaseUnitMat n ω φ) (diagPhaseUnitMat n (-ω) (-φ))
    (midLayer_apply n ω φ)]
  split_ifs
  · have hcos := congr_fun (congr_fun (cosDiagMatC_eq_half_add_diagPhaseUnitMat n ω φ) i) j
    simpa [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using hcos.symm
  · have hsin := congr_fun (congr_fun (I_smul_sinDiagMatC_eq_half_sub_diagPhaseUnitMat n ω φ) i) j
    simpa [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using hsin.symm

/-- Top-left block of `cosBlockEncodingCircuit n ω φ` is $C(\omega, \phi)$. -/
theorem topLeftBlock_cosBlockEncodingCircuit (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    topLeftBlock 1 n (cosBlockEncodingCircuit n ω φ) = cosDiagMatC n ω φ := by
  ext i j
  rw [topLeftBlock_apply]
  exact cosBlockEncodingCircuit_apply_symm n ω φ ⟨0, by decide⟩ ⟨0, by decide⟩ i j

/-- **Theorem 1** (`thm:be`, general phase $\phi$): `cosBlockEncodingCircuit n ω φ` is an exact
$(1, 1)$-block encoding of $C(\omega, \phi)$ (`eq:cos_matrix`). -/
theorem cosBlockEncodingCircuit_isBlockEncoding_phase (n : ℕ) (ω φ : ℝ) :
    IsBlockEncoding 1 n 1 (cosDiagMatC n ω φ) (cosBlockEncodingCircuit n ω φ) := by
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, cosBlockEncodingCircuit_mem_unitaryGroup n ω φ, ?_⟩
  rw [topLeftBlock_cosBlockEncodingCircuit n ω φ]
  simp

/-- **Theorem 1** (`thm:be`, `eq:UA_general`): `cosBlockEncodingCircuit n ω 0` is an exact
$(1, 1)$-block encoding of $C(\omega) = C(\omega, 0)$. -/
theorem cosBlockEncodingCircuit_isBlockEncoding (n : ℕ) (ω : ℝ) :
    IsBlockEncoding 1 n 1 (cosDiagMatC n ω 0) (cosBlockEncodingCircuit n ω 0) :=
  cosBlockEncodingCircuit_isBlockEncoding_phase n ω 0

/-- Output superposition state `eq:resultbe`:
$U_{C(\omega, \phi)} (|0\rangle \otimes |\psi\rangle) =
|0\rangle \otimes C(\omega, \phi)|\psi\rangle +
\mathrm{i} |1\rangle \otimes S(\omega, \phi)|\psi\rangle$. -/
theorem cosBlockEncodingCircuit_apply_zero_ancilla (n : ℕ) (ω φ : ℝ)
    (ψ : Fin (2 ^ n) → ℂ) (a : Fin (2 ^ 1)) (i : Fin (2 ^ n)) :
    (cosBlockEncodingCircuit n ω φ *ᵥ
      fun k ↦ if ((qubitSplitEquiv 1 n) k).1 = 0 then ψ ((qubitSplitEquiv 1 n) k).2 else 0)
      ((qubitSplitEquiv 1 n).symm (a, i)) =
    if a = 0 then (cosDiagMatC n ω φ *ᵥ ψ) i
    else Complex.I * (sinDiagMatC n ω φ *ᵥ ψ) i := by
  simp only [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ k : Fin (2 ^ (1 + n)),
        cosBlockEncodingCircuit n ω φ ((qubitSplitEquiv 1 n).symm (a, i)) k *
          (if ((qubitSplitEquiv 1 n) k).1 = 0 then ψ ((qubitSplitEquiv 1 n) k).2 else 0)) =
      ∑ r : Fin (2 ^ 1) × Fin (2 ^ n),
        cosBlockEncodingCircuit n ω φ ((qubitSplitEquiv 1 n).symm (a, i))
          ((qubitSplitEquiv 1 n).symm r) *
          (if ((qubitSplitEquiv 1 n) ((qubitSplitEquiv 1 n).symm r)).1 = 0 then
            ψ ((qubitSplitEquiv 1 n) ((qubitSplitEquiv 1 n).symm r)).2
          else 0) :=
    (Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm
  rw [hsum, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (0 : Fin (2 ^ 1))
    (fun b hb ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hb])]
  simp only [Equiv.apply_symm_apply, ↓reduceIte, cosBlockEncodingCircuit_apply_symm]
  split_ifs with ha
  · rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-! ### 4. Pauli-$Y$ sine block encoding (`eq:resultbe2`) -/

/-- Circuit $(Y \otimes I) U_{C(\omega, \phi)}$ block-encoding the sine matrix
$S(\omega, \phi)$ (`eq:resultbe2`). -/
noncomputable def sinBlockEncodingCircuit (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ :=
  qubitKron (lift1Qubit QuantumInformation.pauliYMat)
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
    cosBlockEncodingCircuit n ω φ

/-- Unitarity of `sinBlockEncodingCircuit n ω φ`. -/
theorem sinBlockEncodingCircuit_mem_unitaryGroup (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    sinBlockEncodingCircuit n ω φ ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ :=
  Submonoid.mul_mem _
    (qubitKron_mem_unitaryGroup
      (lift1Qubit_mem_unitaryGroup QuantumInformation.pauliYMat_mem_unitaryGroup)
      (Submonoid.one_mem _))
    (cosBlockEncodingCircuit_mem_unitaryGroup n ω φ)

/-- Action of $(Y \otimes I) U_{C(\omega, \phi)}$ on $|0\rangle \otimes |\psi\rangle$
(`eq:resultbe2`):
$(Y \otimes I) U_{C(\omega, \phi)}(|0\rangle \otimes |\psi\rangle) =
|0\rangle \otimes S(\omega, \phi)|\psi\rangle +
\mathrm{i} |1\rangle \otimes C(\omega, \phi)|\psi\rangle$. -/
theorem sinBlockEncodingCircuit_apply_zero_ancilla (n : ℕ) (ω φ : ℝ)
    (ψ : Fin (2 ^ n) → ℂ) (a : Fin (2 ^ 1)) (i : Fin (2 ^ n)) :
    (sinBlockEncodingCircuit n ω φ *ᵥ
      fun k ↦ if ((qubitSplitEquiv 1 n) k).1 = 0 then ψ ((qubitSplitEquiv 1 n) k).2 else 0)
      ((qubitSplitEquiv 1 n).symm (a, i)) =
    if a = 0 then (sinDiagMatC n ω φ *ᵥ ψ) i
    else Complex.I * (cosDiagMatC n ω φ *ᵥ ψ) i := by
  rw [sinBlockEncodingCircuit, ← Matrix.mulVec_mulVec]
  set Ψ₁ : Fin (2 ^ (1 + n)) → ℂ :=
    cosBlockEncodingCircuit n ω φ *ᵥ
      fun k ↦ if ((qubitSplitEquiv 1 n) k).1 = 0 then ψ ((qubitSplitEquiv 1 n) k).2 else 0
  simp only [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ k : Fin (2 ^ (1 + n)),
        qubitKron (lift1Qubit QuantumInformation.pauliYMat)
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          ((qubitSplitEquiv 1 n).symm (a, i)) k * Ψ₁ k) =
      ∑ r : Fin (2 ^ 1) × Fin (2 ^ n),
        qubitKron (lift1Qubit QuantumInformation.pauliYMat)
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm r) *
        Ψ₁ ((qubitSplitEquiv 1 n).symm r) :=
    (Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm
  have hsum2 : ∀ f : Fin (2 ^ 1) → ℂ, (∑ x : Fin (2 ^ 1), f x) = f 0 + f 1 := by
    intro f
    rw [← Equiv.sum_comp (finCongr (pow_one 2)).symm f, Fin.sum_univ_two]
    rfl
  rw [hsum, Fintype.sum_prod_type, hsum2]
  have hcol : ∀ c : Fin (2 ^ 1),
      (∑ j : Fin (2 ^ n),
        qubitKron (lift1Qubit QuantumInformation.pauliYMat)
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm (c, j)) *
        Ψ₁ ((qubitSplitEquiv 1 n).symm (c, j))) =
      lift1Qubit QuantumInformation.pauliYMat a c * Ψ₁ ((qubitSplitEquiv 1 n).symm (c, i)) := by
    intro c
    rw [Finset.sum_eq_single i
      (fun j _ hj ↦ by
        rw [qubitKron_apply_symm]
        simp [hj.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [qubitKron_apply_symm]
    simp
  rw [hcol 0, hcol 1]
  have hΨ₀ : Ψ₁ ((qubitSplitEquiv 1 n).symm (0, i)) = (cosDiagMatC n ω φ *ᵥ ψ) i := by
    simpa [Ψ₁] using cosBlockEncodingCircuit_apply_zero_ancilla n ω φ ψ 0 i
  have hΨ₁ : Ψ₁ ((qubitSplitEquiv 1 n).symm (1, i)) =
      Complex.I * (sinDiagMatC n ω φ *ᵥ ψ) i := by
    simpa [Ψ₁] using cosBlockEncodingCircuit_apply_zero_ancilla n ω φ ψ 1 i
  rw [hΨ₀, hΨ₁]
  have hy00 : lift1Qubit QuantumInformation.pauliYMat 0 0 = 0 := by
    rw [lift1Qubit_apply_zero_zero, QuantumInformation.pauliYMat_apply_zero_zero]
  have hy01 : lift1Qubit QuantumInformation.pauliYMat 0 1 = -Complex.I := by
    rw [lift1Qubit_apply_zero_one, QuantumInformation.pauliYMat_apply_zero_one]
  have hy10 : lift1Qubit QuantumInformation.pauliYMat 1 0 = Complex.I := by
    rw [lift1Qubit_apply_one_zero, QuantumInformation.pauliYMat_apply_one_zero]
  have hy11 : lift1Qubit QuantumInformation.pauliYMat 1 1 = 0 := by
    rw [lift1Qubit_apply_one_one, QuantumInformation.pauliYMat_apply_one_one]
  rcases a with ⟨_ | _ | a, ha⟩
  · change lift1Qubit QuantumInformation.pauliYMat 0 0 * (cosDiagMatC n ω φ *ᵥ ψ) i +
        lift1Qubit QuantumInformation.pauliYMat 0 1 *
          (Complex.I * (sinDiagMatC n ω φ *ᵥ ψ) i) =
      if (0 : Fin (2 ^ 1)) = 0 then (sinDiagMatC n ω φ *ᵥ ψ) i
      else Complex.I * (cosDiagMatC n ω φ *ᵥ ψ) i
    rw [hy00, hy01]
    simp only [zero_mul, zero_add, neg_mul, ← mul_assoc, Complex.I_mul_I, neg_neg, one_mul,
      ↓reduceIte]
  · change lift1Qubit QuantumInformation.pauliYMat 1 0 * (cosDiagMatC n ω φ *ᵥ ψ) i +
        lift1Qubit QuantumInformation.pauliYMat 1 1 *
          (Complex.I * (sinDiagMatC n ω φ *ᵥ ψ) i) =
      if (1 : Fin (2 ^ 1)) = 0 then (sinDiagMatC n ω φ *ᵥ ψ) i
      else Complex.I * (cosDiagMatC n ω φ *ᵥ ψ) i
    rw [hy10, hy11]
    simp
  · omega

/-- Exact $(1, 1)$-block encoding of $S(\omega, \phi)$ via `sinBlockEncodingCircuit`
(`eq:resultbe2`). -/
theorem sinBlockEncodingCircuit_isBlockEncoding (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    IsBlockEncoding 1 n 1 (sinDiagMatC n ω φ) (sinBlockEncodingCircuit n ω φ) := by
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, sinBlockEncodingCircuit_mem_unitaryGroup n ω φ, ?_⟩
  ext i j
  let e : Fin (2 ^ n) → ℂ := Pi.single (M := fun _ ↦ ℂ) j 1
  have hcol := sinBlockEncodingCircuit_apply_zero_ancilla n ω φ e 0 i
  have hlhs :
      (sinBlockEncodingCircuit n ω φ *ᵥ
        fun k ↦ if ((qubitSplitEquiv 1 n) k).1 = 0 then e ((qubitSplitEquiv 1 n) k).2 else 0)
        ((qubitSplitEquiv 1 n).symm (0, i)) =
      topLeftBlock 1 n (sinBlockEncodingCircuit n ω φ) i j := by
    rw [topLeftBlock_apply]
    simp only [Matrix.mulVec, dotProduct]
    have hsum :
        (∑ k : Fin (2 ^ (1 + n)),
          sinBlockEncodingCircuit n ω φ ((qubitSplitEquiv 1 n).symm (0, i)) k *
            (if ((qubitSplitEquiv 1 n) k).1 = 0 then e ((qubitSplitEquiv 1 n) k).2 else 0)) =
        ∑ r : Fin (2 ^ 1) × Fin (2 ^ n),
          sinBlockEncodingCircuit n ω φ ((qubitSplitEquiv 1 n).symm (0, i))
            ((qubitSplitEquiv 1 n).symm r) *
            (if ((qubitSplitEquiv 1 n) ((qubitSplitEquiv 1 n).symm r)).1 = 0 then
              e ((qubitSplitEquiv 1 n) ((qubitSplitEquiv 1 n).symm r)).2
            else 0) :=
      (Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm
    rw [hsum, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (0 : Fin (2 ^ 1))
      (fun b hb ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hb])]
    rw [Finset.sum_eq_single j
      (fun l _ hl ↦ by simp [e, hl])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [e]
  have hrhs : (sinDiagMatC n ω φ *ᵥ e) i = sinDiagMatC n ω φ i j := by
    simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  rw [hlhs, hrhs] at hcol
  simpa using hcol

/-! ### 5. Ancilla measurement probabilities (`eq:188`–`eq:190`) -/

/-- Probability $p_0 = \sum_{k = 0}^{2^n - 1} |c_k|^2 \cos^2(k\omega)$ of measuring the ancilla
qubit in $|0\rangle$ (`main.tex` line 188). -/
noncomputable def ancillaZeroProb (n : ℕ) (ω : ℝ) (c : Fin (2 ^ n) → ℂ) : ℝ :=
  ∑ k : Fin (2 ^ n), ‖c k‖ ^ 2 * Real.cos ((k.val : ℝ) * ω) ^ 2

/-- Probability $p_1 = \sum_{k = 0}^{2^n - 1} |c_k|^2 \sin^2(k\omega)$ of measuring the ancilla
qubit in $|1\rangle$ (`main.tex` line 188). -/
noncomputable def ancillaOneProb (n : ℕ) (ω : ℝ) (c : Fin (2 ^ n) → ℂ) : ℝ :=
  ∑ k : Fin (2 ^ n), ‖c k‖ ^ 2 * Real.sin ((k.val : ℝ) * ω) ^ 2

/-- `ancillaZeroProb` equals the squared Euclidean norm $\sum_k |(C(\omega) c)_k|^2$ of the
$|0\rangle$-ancilla branch of $|\Psi_1\rangle$. -/
theorem ancillaZeroProb_eq_sum_norm_sq (n : ℕ) (ω : ℝ) (c : Fin (2 ^ n) → ℂ) :
    ancillaZeroProb n ω c = ∑ k : Fin (2 ^ n), ‖(cosDiagMatC n ω 0 *ᵥ c) k‖ ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : (cosDiagMatC n ω 0 *ᵥ c) k = (Real.cos ((k.val : ℝ) * ω) : ℂ) * c k := by
    simp only [Matrix.mulVec, dotProduct, cosDiagMatC_apply, add_zero]
    rw [Finset.sum_eq_single k
      (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  rw [hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

/-- Canonical `QuantumInformation.postSelectProb` bridge (`main.tex` line 188):
for `ψ : EuclideanSpace ℂ (Fin (2 ^ n))`, post-selecting `cosBlockEncodingCircuit n ω 0` on
ancilla state `|0⟩` gives `ancillaZeroProb n ω ψ.ofLp`. -/
theorem ancillaZeroProb_eq_postSelectProb (n : ℕ) (ω : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ n))) :
    QuantumInformation.postSelectProb
        ((cosBlockEncodingCircuit n ω 0).reindex (qubitSplitEquiv 1 n) (qubitSplitEquiv 1 n))
        ⟨0, Nat.two_pow_pos 1⟩ ψ =
      ancillaZeroProb n ω ψ.ofLp := by
  rw [QuantumInformation.postSelectProb_apply, EuclideanSpace.norm_sq_eq,
    ancillaZeroProb_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htop :
      QuantumInformation.topLeftBlock (⟨0, Nat.two_pow_pos 1⟩ : Fin (2 ^ 1))
          ((cosBlockEncodingCircuit n ω 0).reindex (qubitSplitEquiv 1 n) (qubitSplitEquiv 1 n)) =
        cosDiagMatC n ω 0 :=
    topLeftBlock_cosBlockEncodingCircuit n ω 0
  rw [htop]
  rfl

/-- Normalization identity $p_0 + p_1 = 1$ for any normalized state $\sum_k |c_k|^2 = 1$
(`main.tex` line 188). -/
theorem ancillaZeroProb_add_ancillaOneProb (n : ℕ) (ω : ℝ) {c : Fin (2 ^ n) → ℂ}
    (hc : (∑ k : Fin (2 ^ n), ‖c k‖ ^ 2) = 1) :
    ancillaZeroProb n ω c + ancillaOneProb n ω c = 1 := by
  rw [ancillaZeroProb, ancillaOneProb, ← Finset.sum_add_distrib]
  have hterm : ∀ k : Fin (2 ^ n),
      ‖c k‖ ^ 2 * Real.cos ((k.val : ℝ) * ω) ^ 2 +
        ‖c k‖ ^ 2 * Real.sin ((k.val : ℝ) * ω) ^ 2 = ‖c k‖ ^ 2 := by
    intro k
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  simp_rw [hterm, hc]

/-- Half-angle Fourier identity $p_0 = \frac{1}{2} + \frac{1}{2}\sum_{k = 0}^{2^n - 1}
|c_k|^2 \cos(2k\omega)$ (`main.tex` line 190). -/
theorem ancillaZeroProb_eq_half_add (n : ℕ) (ω : ℝ) {c : Fin (2 ^ n) → ℂ}
    (hc : (∑ k : Fin (2 ^ n), ‖c k‖ ^ 2) = 1) :
    ancillaZeroProb n ω c =
      1 / 2 + 1 / 2 * ∑ k : Fin (2 ^ n), ‖c k‖ ^ 2 * Real.cos (2 * ((k.val : ℝ) * ω)) := by
  have hterm : ∀ k : Fin (2 ^ n),
      ‖c k‖ ^ 2 * Real.cos ((k.val : ℝ) * ω) ^ 2 =
        1 / 2 * ‖c k‖ ^ 2 + 1 / 2 * (‖c k‖ ^ 2 * Real.cos (2 * ((k.val : ℝ) * ω))) := by
    intro k
    have hcos2 : Real.cos ((k.val : ℝ) * ω) ^ 2 = (1 + Real.cos (2 * ((k.val : ℝ) * ω))) / 2 := by
      have := Real.cos_two_mul ((k.val : ℝ) * ω)
      linarith
    rw [hcos2]
    ring
  rw [ancillaZeroProb]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hc, mul_one]

/-- Bounds $0 \le p_0 \le 1$ for any normalized initial state. -/
theorem ancillaZeroProb_bounds (n : ℕ) (ω : ℝ) {c : Fin (2 ^ n) → ℂ}
    (hc : (∑ k : Fin (2 ^ n), ‖c k‖ ^ 2) = 1) :
    0 ≤ ancillaZeroProb n ω c ∧ ancillaZeroProb n ω c ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun k _ ↦ by positivity, ?_⟩
  have h1 : 0 ≤ ancillaOneProb n ω c := Finset.sum_nonneg fun k _ ↦ by positivity
  linarith [ancillaZeroProb_add_ancillaOneProb n ω hc]

/-- For a single computational basis state $|k_0\rangle$, $p_0 = \cos^2(k_0 \omega)$
(`main.tex` line 190). -/
theorem ancillaZeroProb_basisState (n : ℕ) (ω : ℝ) (k₀ : Fin (2 ^ n)) :
    ancillaZeroProb n ω (Pi.single k₀ 1) = Real.cos ((k₀.val : ℝ) * ω) ^ 2 := by
  rw [ancillaZeroProb, Finset.sum_eq_single k₀
    (fun k _ hk ↦ by simp [hk.symm])
    (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]
  simp

private theorem uniformState_norm_sq_sum (n : ℕ) :
    (∑ _k : Fin (2 ^ n), ‖((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ)‖ ^ 2) = 1 := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
    Real.sq_sqrt hpos.le]
  push_cast
  exact mul_inv_cancel₀ hpos.ne'

/-- Uniform superposition measurement probability (`main.tex` line 190 & `fig:plot_compare`):
for $c_k = 2^{-n/2}$, $p_0(\omega) = \frac{1}{2} + \frac{1}{2^{n+1}} \sum_{k=0}^{2^n-1}
\cos(2k\omega)$. -/
theorem ancillaZeroProb_uniformState (n : ℕ) (ω : ℝ) :
    let c : Fin (2 ^ n) → ℂ := fun _ ↦ ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ)
    (∑ k : Fin (2 ^ n), ‖c k‖ ^ 2) = 1 ∧
      ancillaZeroProb n ω c =
        1 / 2 + 1 / (2 * (2 ^ n : ℝ)) * ∑ k : Fin (2 ^ n), Real.cos (2 * ((k.val : ℝ) * ω)) := by
  intro c
  have hnorm : (∑ k : Fin (2 ^ n), ‖c k‖ ^ 2) = 1 := uniformState_norm_sq_sum n
  refine ⟨hnorm, ?_⟩
  rw [ancillaZeroProb_eq_half_add n ω hnorm]
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hcoef : ∀ k : Fin (2 ^ n), ‖c k‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := fun _ ↦ by
    simp [c, Real.sq_sqrt hpos.le]
  simp_rw [hcoef, ← Finset.mul_sum]
  ring

/-- At $\omega = 0$, the uniform superposition measurement probability equals $1$. -/
theorem ancillaZeroProb_uniformState_zero (n : ℕ) :
    ancillaZeroProb n 0 (fun _ : Fin (2 ^ n) ↦ ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ)) = 1 := by
  have h := (ancillaZeroProb_uniformState n 0).2
  rw [h]
  simp only [mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  field_simp [hpos.ne']
  push_cast
  ring

/-- At $\omega = \pi$, the uniform superposition measurement probability equals $1$. -/
theorem ancillaZeroProb_uniformState_pi (n : ℕ) :
    ancillaZeroProb n Real.pi (fun _ : Fin (2 ^ n) ↦ ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ)) = 1 := by
  have h := (ancillaZeroProb_uniformState n Real.pi).2
  rw [h]
  have hcos : ∀ k : Fin (2 ^ n), Real.cos (2 * ((k.val : ℝ) * Real.pi)) = 1 := fun k ↦ by
    have harg : 2 * ((k.val : ℝ) * Real.pi) = 0 + k.val * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  simp_rw [hcos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  field_simp [hpos.ne']
  push_cast
  ring

/-! ### 6. Bitwise complement and multi-target CNOT gate (`fig:circuit_new`) -/

/-- Bitwise complement permutation matrix $X^{\otimes n}$ on $n$ qubits mapping computational basis
state $|k\rangle$ to $|\mathrm{rev}(k)\rangle$ where $\mathrm{rev}(k) = 2^n - 1 - k$. -/
def bitComplementMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j : Fin (2 ^ n) ↦ if i = Fin.rev j then 1 else 0

@[simp, grind =]
theorem bitComplementMat_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    bitComplementMat n i j = if i = Fin.rev j then 1 else 0 := rfl

theorem bitComplementMat_mul_self (n : ℕ) :
    bitComplementMat n * bitComplementMat n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev i)
    (fun k _ hk ↦ by
      have hik : i ≠ Fin.rev k := fun h ↦ hk (by rw [h, Fin.rev_rev])
      simp [hik])
    (fun hi ↦ absurd (Finset.mem_univ _) hi)]
  by_cases hij : i = j
  · subst hij
    simp
  · have hrev : Fin.rev i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_injective h)
    simp [hij, hrev]

theorem bitComplementMat_mem_unitaryGroup (n : ℕ) :
    bitComplementMat n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hconj : (bitComplementMat n)ᴴ = bitComplementMat n := by
    ext i j
    simp only [Matrix.conjTranspose_apply, bitComplementMat_apply]
    by_cases h : i = Fin.rev j
    · subst h
      simp
    · have h' : j ≠ Fin.rev i := fun h0 ↦ h (by rw [h0, Fin.rev_rev])
      simp [h, h']
  rw [hconj, bitComplementMat_mul_self]

/-- Multi-target CNOT gate $\mathrm{CNOT}_{0 \to \{1,\dots,n\}} =
|0\rangle\langle 0| \otimes I + |1\rangle\langle 1| \otimes X^{\otimes n}$ (`fig:circuit_new`). -/
def cnotAllTargets (n : ℕ) : Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ :=
  ctrl1Gate (bitComplementMat n)

/-- Definitional expansion of `cnotAllTargets`. -/
theorem cnotAllTargets_def (n : ℕ) :
    cnotAllTargets n = ctrl1Gate (bitComplementMat n) :=
  rfl

theorem cnotAllTargets_mem_unitaryGroup (n : ℕ) :
    cnotAllTargets n ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ :=
  ctrl1Gate_mem_unitaryGroup (bitComplementMat_mem_unitaryGroup n)

/-- Conjugating $V(\omega)$ by $X^{\otimes n}$ reverses the bit-string order, yielding
$X^{\otimes n} V(\omega) X^{\otimes n} = e^{\mathrm{i}(2^n - 1)\omega} V(-\omega)$. -/
theorem bitComplementMat_conj_diagPhaseUnitMat (n : ℕ) (ω : ℝ) :
    bitComplementMat n * diagPhaseUnitMat n ω 0 * bitComplementMat n =
      Complex.exp (Complex.I * ((((2 ^ n - 1 : ℕ) : ℝ) * ω : ℝ) : ℂ)) •
        diagPhaseUnitMat n (-ω) 0 := by
  ext i j
  rw [Matrix.mul_apply]
  have hleft : ∀ k : Fin (2 ^ n),
      (bitComplementMat n * diagPhaseUnitMat n ω 0) i k =
        if i = Fin.rev k then
          Complex.exp (Complex.I * (((k.val : ℝ) * ω : ℝ) : ℂ))
        else 0 := by
    intro k
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single k
      (fun l _ hl ↦ by simp [diagPhaseUnitMat_apply, hl])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [bitComplementMat_apply, diagPhaseUnitMat_apply]
  simp_rw [hleft]
  rw [Finset.sum_eq_single (Fin.rev i)
    (fun k _ hk ↦ by
      have hik : i ≠ Fin.rev k := fun h ↦ hk (by rw [h, Fin.rev_rev])
      simp [hik])
    (fun hi ↦ absurd (Finset.mem_univ _) hi)]
  simp only [Fin.rev_rev, ↓reduceIte, bitComplementMat_apply, Matrix.smul_apply,
    diagPhaseUnitMat_apply, add_zero, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, ← Complex.exp_add]
    congr 1
    have hrev_val : ((Fin.rev i).val : ℝ) = ((2 ^ n - 1 : ℕ) : ℝ) - (i.val : ℝ) := by
      have hle1 : i.val + 1 ≤ 2 ^ n := i.isLt
      have hle2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      simp only [Fin.val_rev]
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
      push_cast
      ring
    rw [hrev_val]
    push_cast
    ring
  · have hrev : Fin.rev i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_injective h)
    simp [hij, hrev]

end Papers.arxiv_2602_10589
